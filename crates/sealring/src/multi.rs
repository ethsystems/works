//! Suite v2: one note sealed to a fixed number of reader slots.

use core::{
    fmt,
    marker::PhantomData,
};

#[cfg(not(feature = "std"))]
use alloc::{
    borrow::Cow,
    vec,
    vec::Vec,
};
#[cfg(feature = "std")]
use std::{
    borrow::Cow,
    vec,
    vec::Vec,
};

use chacha20poly1305::{
    AeadInOut,
    Nonce,
    Tag,
};
use rand_core::CryptoRng;
use sha2::{
    Digest,
    Sha256,
};
use subtle::ConstantTimeEq;
use zeroize::{
    Zeroize,
    Zeroizing,
};

use crate::{
    domain::Domain,
    envelope::{
        AEAD_TAG_LEN,
        COMMIT_LEN,
        MAX_CT_LEN,
    },
    error::{
        OpenError,
        ParseError,
        SealError,
    },
    kem::{
        DeterministicKem,
        Kem,
    },
    recipient::Recipient,
    seal::{
        Derived,
        KEY_LEN,
        cipher_from,
        decrypt_note,
        encrypt_note,
        expand_parts,
        is_all_zero,
        suite_asserts,
    },
};

/// Suite v2 version byte, the first byte of every multi-reader envelope.
const VERSION: u8 = 2;

/// Byte length of the suite v2 header: version, kem id, and slot count.
const HEADER_LEN: usize = 3;

/// Byte length of one reader slot: the commit tag, then the content key
/// encrypted under the slot key.
pub const SLOT_LEN: usize = COMMIT_LEN + KEY_LEN + AEAD_TAG_LEN;

/// Largest number of reader slots one envelope carries.
pub const MAX_SLOTS: u8 = 16;

/// HKDF-SHA256 salt for the per-slot key, nonce, and commit tag.
const SALT_SLOT: &[u8] = b"sealring/v2";

/// HKDF-SHA256 salt for the payload key and nonce.
const SALT_PAYLOAD: &[u8] = b"sealring/v2/payload";

/// The most parts an envelope's epk bytes come in: the shared part, then one
/// per slot.
const EPK_PARTS: usize = 1 + MAX_SLOTS as usize;

/// A suite v2 envelope: one note sealed to a fixed number of reader slots.
///
/// Wire format: `version (1) | kem_id (1) | slots (1) | epk_shared
/// (SHARED_EPK_LEN) | (epk_i (SLOT_EPK_LEN) | slot_i (SLOT_LEN)) x slots |
/// payload_commit (32) | ct`. Like [`SealedNote`](crate::SealedNote), parsing
/// checks structure only.
pub struct MultiSealedNote<K, B> {
    bytes: B,
    _kem: PhantomData<fn() -> K>,
}

impl<K: Kem, B: AsRef<[u8]>> MultiSealedNote<K, B> {
    /// Validates the header and length of `bytes` and wraps them.
    pub fn parse(bytes: B) -> Result<Self, ParseError<B>> {
        // Every envelope passes through here, so this covers the whole suite.
        const { epk_asserts::<K>() };
        let len = bytes.as_ref().len();
        let one_slot_len = ct_start::<K>(1) + AEAD_TAG_LEN;
        if len < one_slot_len {
            return Err(ParseError::too_short(bytes, one_slot_len, len));
        }

        let (version, kem_id, slots) =
            (bytes.as_ref()[0], bytes.as_ref()[1], bytes.as_ref()[2]);
        if version != VERSION {
            return Err(ParseError::wrong_version(bytes, VERSION, version));
        }
        if kem_id != K::KEM_ID {
            return Err(ParseError::wrong_kem_id(bytes, K::KEM_ID, kem_id));
        }
        if slots == 0 || slots > MAX_SLOTS {
            return Err(ParseError::slot_count(bytes, MAX_SLOTS, slots));
        }

        let ct_start = ct_start::<K>(slots);
        let min_len = ct_start + AEAD_TAG_LEN;
        if len < min_len {
            return Err(ParseError::too_short(bytes, min_len, len));
        }
        let ct_len = len - ct_start;
        if ct_len > MAX_CT_LEN {
            return Err(ParseError::ct_too_long(bytes, MAX_CT_LEN, ct_len));
        }

        Ok(Self {
            bytes,
            _kem: PhantomData,
        })
    }

    /// The suite version byte, always 2.
    pub fn version(&self) -> u8 {
        self.bytes.as_ref()[0]
    }

    /// The KEM identifier byte, always `K::KEM_ID`.
    pub fn kem_id(&self) -> u8 {
        self.bytes.as_ref()[1]
    }

    /// The number of reader slots.
    pub fn slots(&self) -> u8 {
        self.bytes.as_ref()[2]
    }

    /// The epk bytes every slot shares. Empty for a KEM that encapsulates
    /// per slot.
    pub fn epk(&self) -> &[u8] {
        &self.bytes.as_ref()[HEADER_LEN..HEADER_LEN + K::SHARED_EPK_LEN]
    }

    /// The epk bytes only the slot at `index` carries, or `None` past the
    /// last slot. Empty for a KEM whose slots share one epk.
    pub fn slot_epk(&self, index: u8) -> Option<&[u8]> {
        let start = self.slot_start(index)?;
        Some(&self.bytes.as_ref()[start..start + K::SLOT_EPK_LEN])
    }

    /// The slot at `index`, or `None` past the last slot.
    pub fn slot(&self, index: u8) -> Option<&[u8; SLOT_LEN]> {
        let start = self.slot_start(index)? + K::SLOT_EPK_LEN;
        self.bytes.as_ref()[start..].first_chunk()
    }

    /// Offset of `epk_index | slot_index`, or `None` past the last slot.
    fn slot_start(&self, index: u8) -> Option<usize> {
        (index < self.slots()).then(|| {
            HEADER_LEN + K::SHARED_EPK_LEN + usize::from(index) * slot_stride::<K>()
        })
    }

    /// `epk_shared`, then the epk part of each slot: concatenated, the bytes
    /// the payload key binds. Entries past the last slot are empty.
    fn epk_parts(&self) -> [&[u8]; EPK_PARTS] {
        let mut parts: [&[u8]; EPK_PARTS] = [&[]; EPK_PARTS];
        parts[0] = self.epk();
        for (part, index) in parts[1..].iter_mut().zip(0..self.slots()) {
            *part = self.slot_epk(index).expect("index is below slots");
        }
        parts
    }

    /// The commit tag of the payload key, which every slot's content key
    /// must reproduce.
    pub fn payload_commit(&self) -> &[u8; COMMIT_LEN] {
        let start = ct_start::<K>(self.slots()) - COMMIT_LEN;
        self.bytes.as_ref()[start..]
            .first_chunk()
            .expect("parse validated the payload commit length")
    }

    /// The payload ciphertext, AEAD tag included.
    pub fn ct(&self) -> &[u8] {
        &self.bytes.as_ref()[ct_start::<K>(self.slots())..]
    }

    /// The full envelope bytes.
    pub fn as_bytes(&self) -> &[u8] {
        self.bytes.as_ref()
    }
}

impl<K, B: AsRef<[u8]>> fmt::Debug for MultiSealedNote<K, B> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MultiSealedNote")
            .field("len", &self.bytes.as_ref().len())
            .finish()
    }
}

/// Compile-time suite v2 invariants on a KEM's epk split: the two parts make
/// up exactly what `decap` takes, and all of them together fit the u16
/// prefix of the payload KDF info field that binds them.
const fn epk_asserts<K: Kem>() {
    assert!(
        K::SHARED_EPK_LEN + K::SLOT_EPK_LEN == K::EPK_LEN,
        "the shared and per-slot epk parts must add up to one epk"
    );
    assert!(
        K::SHARED_EPK_LEN + MAX_SLOTS as usize * K::SLOT_EPK_LEN <= u16::MAX as usize,
        "the epk parts of a full envelope must fit their u16 kdf info length prefix"
    );
}

/// Byte length of one reader slot on the wire: its epk part, then the slot.
const fn slot_stride<K: Kem>() -> usize {
    K::SLOT_EPK_LEN + SLOT_LEN
}

/// Offset of the payload ciphertext in an envelope with `slots` slots.
fn ct_start<K: Kem>(slots: u8) -> usize {
    HEADER_LEN + K::SHARED_EPK_LEN + usize::from(slots) * slot_stride::<K>() + COMMIT_LEN
}

/// The epk part of slot `slot` in `slot_epks`, the per-slot tail of what
/// [`DeterministicKem::encap_multi`] writes.
fn slot_epk_of<K: Kem>(slot_epks: &[u8], slot: usize) -> &[u8] {
    &slot_epks[slot * K::SLOT_EPK_LEN..][..K::SLOT_EPK_LEN]
}

/// `epk_shared | epk_i`, what reader `i` decapsulates and its slot binds.
/// Borrows when either part is empty.
fn join_epk<'a>(shared: &'a [u8], slot: &'a [u8]) -> Cow<'a, [u8]> {
    match (shared, slot) {
        ([], epk) | (epk, []) => Cow::Borrowed(epk),
        _ => Cow::Owned([shared, slot].concat()),
    }
}

/// The u16 big-endian length prefix of a KDF info field `len` bytes long.
fn lp(len: usize) -> [u8; 2] {
    u16::try_from(len)
        .expect("kdf info field longer than u16::MAX")
        .to_be_bytes()
}

/// Derives the key, nonce, and commit tag of slot `slot` from `shared`.
///
/// The info is `lp(2) lp(kem_id) lp(slots) lp(slot) lp(tag) lp(context)
/// lp(epk_shared | slot_epk) lp(pk)`, handed to HKDF in parts so that none of
/// it is copied.
fn derive_slot<K: Kem, D: Domain>(
    shared: &[u8],
    slots: u8,
    slot: u8,
    context: &[u8],
    epk_shared: &[u8],
    slot_epk: &[u8],
    pk: &[u8],
) -> Derived {
    expand_parts(
        SALT_SLOT,
        shared,
        &[
            &[0, 1, VERSION, 0, 1, K::KEM_ID, 0, 1, slots, 0, 1, slot],
            &lp(D::DOMAIN_TAG.len()),
            D::DOMAIN_TAG.as_bytes(),
            &lp(context.len()),
            context,
            &lp(epk_shared.len() + slot_epk.len()),
            epk_shared,
            slot_epk,
            &lp(pk.len()),
            pk,
        ],
    )
}

/// Derives the payload key, nonce, and commit tag from `content_key`.
///
/// The info is `lp(2) lp(kem_id) lp(slots) lp(tag) lp(context) lp(epks)`,
/// where `epks` concatenate to `epk_shared | epk_0 | .. | epk_{slots-1}`. It
/// is handed to HKDF in parts so that none of it is copied.
fn derive_payload<K: Kem, D: Domain>(
    content_key: &[u8],
    slots: u8,
    context: &[u8],
    epks: &[&[u8]; EPK_PARTS],
) -> Derived {
    const FIXED_PARTS: usize = 6;
    let head = [0, 1, VERSION, 0, 1, K::KEM_ID, 0, 1, slots];
    let tag_len = lp(D::DOMAIN_TAG.len());
    let context_len = lp(context.len());
    let epks_len = lp(epks.iter().map(|part| part.len()).sum());

    let mut parts: [&[u8]; FIXED_PARTS + EPK_PARTS] = [&[]; FIXED_PARTS + EPK_PARTS];
    parts[..FIXED_PARTS].copy_from_slice(&[
        &head,
        &tag_len,
        D::DOMAIN_TAG.as_bytes(),
        &context_len,
        context,
        &epks_len,
    ]);
    parts[FIXED_PARTS..].copy_from_slice(epks);
    expand_parts(SALT_PAYLOAD, content_key, &parts)
}

/// The aad of every slot's key wrap: `SHA-256(payload_commit || ct)`.
fn payload_hash(payload_commit: &[u8], ct: &[u8]) -> [u8; 32] {
    Sha256::new()
        .chain_update(payload_commit)
        .chain_update(ct)
        .finalize()
        .into()
}

/// Seals `note` to up to `N` readers under domain `D`, binding `context` and
/// `aad`.
///
/// The envelope is a pure function of the arguments, so a proof can
/// recompute it from the sender's secrets. `esk` is the ephemeral secret
/// key, `content_key` the payload key, and `filler[i]` the bytes slot `i`
/// carries when `recipients[i]` is `None`, after the epk part the KEM gives
/// that slot. All three must be fresh and uniformly random per envelope, for
/// example from [`DeterministicKem::generate_sk`] and a `CryptoRng`; reusing
/// them breaks confidentiality, and non-random filler marks the empty slots.
///
/// Slot `i` binds its position, the slot count, the domain tag, `context`,
/// its epk bytes, and reader `i`'s public key, so a slot moved to another
/// position or opened under another context does not open.
///
/// The payload commit makes the content key committing: a sender cannot hand
/// two readers different content keys that both open the payload. Each slot
/// also binds the payload, so a reader cannot rewrite the payload other
/// readers see. The payload key binds every slot's epk bytes.
///
/// # Security
///
/// `esk` and `content_key` must never repeat across envelopes. A repeated
/// `esk` repeats every slot's key and nonce; repeating both repeats the
/// payload's key and nonce. Never derive them from the note alone.
///
/// Returns `Err(SealError)` when every recipient is `None`, an empty slot's
/// filler is all zero, a recipient key gives no shared secret or an all-zero
/// one, `content_key` is all zero, `context` is longer than `u16::MAX`
/// bytes, or the note fails to encode.
pub fn seal_multi<K: DeterministicKem, D: Domain, const N: usize>(
    esk: &K::SecretKey,
    content_key: &[u8; KEY_LEN],
    filler: &[[u8; SLOT_LEN]; N],
    recipients: &[Option<&K::PublicKey>; N],
    note: &D::Note,
    context: &[u8],
    aad: &[u8],
) -> Result<MultiSealedNote<K, Vec<u8>>, SealError> {
    const {
        suite_asserts::<K, D>();
        assert!(
            N >= 1 && N <= MAX_SLOTS as usize,
            "slot count must be in 1..=MAX_SLOTS"
        );
    };
    let slots = u8::try_from(N).map_err(|_| SealError)?;
    if context.len() > usize::from(u16::MAX)
        || is_all_zero(content_key)
        || recipients.iter().all(Option::is_none)
    {
        return Err(SealError);
    }

    let mut epks = vec![0u8; K::SHARED_EPK_LEN + N * K::SLOT_EPK_LEN];
    let mut shared: [Option<K::SharedSecret>; N] = [const { None }; N];
    K::encap_multi(esk, recipients, &mut epks, &mut shared);
    let (epk_shared, slot_epks) = epks.split_at(K::SHARED_EPK_LEN);

    let sealed = (|| {
        let mut epk_parts: [&[u8]; EPK_PARTS] = [&[]; EPK_PARTS];
        epk_parts[0] = &epks;
        let payload = derive_payload::<K, D>(content_key, slots, context, &epk_parts);
        let ct = encrypt_note::<D>(&payload, note, aad)?;
        let bound = payload_hash(&payload.commit, &ct);

        let mut bytes = Vec::with_capacity(ct_start::<K>(slots) + ct.len());
        bytes.extend_from_slice(&[VERSION, K::KEM_ID, slots]);
        bytes.extend_from_slice(epk_shared);
        for slot in 0..slots {
            let index = usize::from(slot);
            let slot_epk = slot_epk_of::<K>(slot_epks, index);
            bytes.extend_from_slice(slot_epk);
            match (recipients[index], &shared[index]) {
                (None, _) if !is_all_zero(&filler[index]) => {
                    bytes.extend_from_slice(&filler[index]);
                }
                (Some(pk), Some(secret)) if !is_all_zero(secret.as_ref()) => {
                    let derived = derive_slot::<K, D>(
                        secret.as_ref(),
                        slots,
                        slot,
                        context,
                        epk_shared,
                        slot_epk,
                        K::encode_pk(pk).as_ref(),
                    );
                    // Encrypted in place, so the content key is never
                    // copied to the heap.
                    let mut wrapped_key = Zeroizing::new(*content_key);
                    let tag = cipher_from(&derived.key)
                        .encrypt_inout_detached(
                            &Nonce::from(derived.nonce),
                            &bound,
                            wrapped_key.as_mut_slice().into(),
                        )
                        .map_err(|_| SealError)?;
                    bytes.extend_from_slice(&derived.commit);
                    bytes.extend_from_slice(wrapped_key.as_slice());
                    bytes.extend_from_slice(&tag);
                }
                _ => return Err(SealError),
            }
        }
        bytes.extend_from_slice(&payload.commit);
        bytes.extend_from_slice(&ct);
        Ok(bytes)
    })();
    for secret in shared.iter_mut().flatten() {
        secret.zeroize();
    }

    MultiSealedNote::parse(sealed?).map_err(|_| SealError)
}

/// Opens slot `slot` of `envelope` for `recipient`, binding `context` and
/// `aad`.
///
/// Returns `Ok(None)` when the slot's commit does not match this key: the
/// slot is empty, belongs to another reader, or was sealed at another
/// position, under another context or domain. A slot index past the last
/// slot also gives `Ok(None)`. Returns `Err` when the commit matches but
/// the content key fails to unwrap or to match the payload commit, or
/// decryption, note decoding, or [`Domain::verify`] fails.
///
/// `slot` is the index of the reader's role; a reader knows its index.
pub fn open_slot<K: Kem, D: Domain, B: AsRef<[u8]>>(
    recipient: &Recipient<K>,
    slot: u8,
    envelope: &MultiSealedNote<K, B>,
    context: &[u8],
    aad: &[u8],
) -> Result<Option<D::Note>, OpenError> {
    const { suite_asserts::<K, D>() };

    let (Some(sealed), Some(slot_epk)) = (envelope.slot(slot), envelope.slot_epk(slot))
    else {
        return Ok(None);
    };
    // `seal_multi` refuses a context this long, so no slot opens under it.
    if context.len() > usize::from(u16::MAX) {
        return Ok(None);
    }
    let epk = join_epk(envelope.epk(), slot_epk);
    let Some(mut shared) = K::decap(recipient.secret_key(), &epk) else {
        return Ok(None);
    };

    let derived = derive_slot::<K, D>(
        shared.as_ref(),
        envelope.slots(),
        slot,
        context,
        envelope.epk(),
        slot_epk,
        recipient.pk_encoded(),
    );
    shared.zeroize();

    let (commit, wrapped) = sealed.split_at(COMMIT_LEN);
    if !bool::from(derived.commit.as_slice().ct_eq(commit)) {
        return Ok(None);
    }
    let (wrapped_key, tag) = wrapped.split_at(KEY_LEN);
    let tag = Tag::try_from(tag).expect("a slot ends in an AEAD tag");
    // Decrypted in place, so the content key never reaches the heap.
    let mut content_key = Zeroizing::new([0u8; KEY_LEN]);
    content_key.copy_from_slice(wrapped_key);
    cipher_from(&derived.key)
        .decrypt_inout_detached(
            &Nonce::from(derived.nonce),
            &payload_hash(envelope.payload_commit(), envelope.ct()),
            content_key.as_mut_slice().into(),
            &tag,
        )
        .map_err(|_| OpenError::Aead)?;

    let derived = derive_payload::<K, D>(
        content_key.as_slice(),
        envelope.slots(),
        context,
        &envelope.epk_parts(),
    );
    drop(content_key);
    if !bool::from(derived.commit.as_slice().ct_eq(envelope.payload_commit())) {
        return Err(OpenError::Aead);
    }

    decrypt_note::<D>(&derived, envelope.ct(), aad).map(Some)
}

/// Builds a padding envelope with `slots` slots and room for a
/// `plaintext_len`-byte note.
///
/// It has the header and length of a real envelope, the epk bytes of one
/// sealed under a fresh ephemeral key with every slot empty, and random bytes
/// in place of the slots, the payload commit, and the ciphertext, so it
/// cannot be told apart from one, and no slot opens.
///
/// The ephemeral secret key is dropped here; it is wiped only if
/// `K::SecretKey` wipes itself on drop.
///
/// Returns `Err(SealError)` when `slots` is outside `1..=MAX_SLOTS` or the
/// ciphertext would exceed [`MAX_CT_LEN`](crate::MAX_CT_LEN).
pub fn dummy_multi<K: DeterministicKem>(
    slots: u8,
    plaintext_len: usize,
    rng: &mut impl CryptoRng,
) -> Result<MultiSealedNote<K, Vec<u8>>, SealError> {
    if slots == 0 || slots > MAX_SLOTS || plaintext_len > MAX_CT_LEN - AEAD_TAG_LEN {
        return Err(SealError);
    }
    let count = usize::from(slots);
    let mut epks = vec![0u8; K::SHARED_EPK_LEN + count * K::SLOT_EPK_LEN];
    let mut shared: [Option<K::SharedSecret>; MAX_SLOTS as usize] =
        [const { None }; MAX_SLOTS as usize];
    K::encap_multi(
        &K::generate_sk(rng),
        &[None; MAX_SLOTS as usize][..count],
        &mut epks,
        &mut shared[..count],
    );
    let (epk_shared, slot_epks) = epks.split_at(K::SHARED_EPK_LEN);

    let slots_start = HEADER_LEN + K::SHARED_EPK_LEN;
    let mut bytes = vec![0u8; ct_start::<K>(slots) + plaintext_len + AEAD_TAG_LEN];
    bytes[..HEADER_LEN].copy_from_slice(&[VERSION, K::KEM_ID, slots]);
    bytes[HEADER_LEN..slots_start].copy_from_slice(epk_shared);
    let (slot_region, tail) =
        bytes[slots_start..].split_at_mut(count * slot_stride::<K>());
    for (slot, chunk) in slot_region.chunks_exact_mut(slot_stride::<K>()).enumerate() {
        let (epk_dst, slot_dst) = chunk.split_at_mut(K::SLOT_EPK_LEN);
        epk_dst.copy_from_slice(slot_epk_of::<K>(slot_epks, slot));
        rng.fill_bytes(slot_dst);
    }
    rng.fill_bytes(tail);

    MultiSealedNote::parse(bytes).map_err(|_| SealError)
}

#[cfg(test)]
mod tests {
    use rand_chacha::ChaCha20Rng;
    use rand_core::SeedableRng;

    use super::*;
    use crate::test_util::{
        MockKem,
        TestDomain,
    };

    const CONTEXT: &[u8] = b"zone-a";
    const AAD: &[u8] = b"multi-aad";

    struct Fixture {
        readers: [Recipient<MockKem>; 2],
        filler: [[u8; SLOT_LEN]; 3],
        envelope: MultiSealedNote<MockKem, Vec<u8>>,
    }

    /// Seals `[1, 2, 3]` to `[reader 0, reader 1, empty]`.
    fn fixture() -> Fixture {
        let readers = [
            Recipient::<MockKem>::new([1u8; 32]),
            Recipient::<MockKem>::new([2u8; 32]),
        ];
        let filler = [[0xF0u8; SLOT_LEN], [0xF1; SLOT_LEN], [0xF2; SLOT_LEN]];
        let envelope = seal_multi::<MockKem, TestDomain, 3>(
            &[9u8; 32],
            &[7u8; 32],
            &filler,
            &[
                Some(readers[0].public_key()),
                Some(readers[1].public_key()),
                None,
            ],
            &vec![1, 2, 3],
            CONTEXT,
            AAD,
        )
        .unwrap();
        Fixture {
            readers,
            filler,
            envelope,
        }
    }

    fn open(
        reader: &Recipient<MockKem>,
        slot: u8,
        envelope: &MultiSealedNote<MockKem, Vec<u8>>,
    ) -> Result<Option<Vec<u8>>, OpenError> {
        open_slot::<MockKem, TestDomain, _>(reader, slot, envelope, CONTEXT, AAD)
    }

    #[test]
    fn each_reader_opens_only_its_own_slot() {
        let f = fixture();
        for (i, reader) in (0u8..).zip(&f.readers) {
            for slot in 0..4 {
                let expected = (slot == i).then(|| vec![1, 2, 3]);
                assert_eq!(open(reader, slot, &f.envelope), Ok(expected));
            }
        }
    }

    #[test]
    fn layout_and_empty_slot_filler() {
        let f = fixture();
        let envelope = &f.envelope;
        assert_eq!(envelope.version(), VERSION);
        assert_eq!(envelope.kem_id(), MockKem::KEM_ID);
        assert_eq!(envelope.slots(), 3);
        assert_eq!(envelope.slot(2), Some(&f.filler[2]));
        assert_eq!(envelope.slot(3), None);
        assert_eq!(envelope.ct().len(), 3 + AEAD_TAG_LEN);
        assert_eq!(
            envelope.as_bytes().len(),
            HEADER_LEN + MockKem::EPK_LEN + 3 * SLOT_LEN + COMMIT_LEN + 3 + AEAD_TAG_LEN
        );
    }

    #[test]
    fn moved_slot_does_not_open() {
        let f = fixture();
        let mut bytes = f.envelope.as_bytes().to_vec();
        let at = |i: usize| HEADER_LEN + MockKem::EPK_LEN + i * SLOT_LEN;
        bytes.copy_within(at(0)..at(1), at(1));
        let moved = MultiSealedNote::<MockKem, _>::parse(bytes).unwrap();
        assert_eq!(open(&f.readers[0], 1, &moved), Ok(None));
    }

    #[test]
    fn spliced_content_key_fails_the_payload_commit() {
        // Same esk, slot count, and context, so a slot from `other` passes its
        // own commit in `f.envelope`; only its content key differs.
        let f = fixture();
        let other = seal_multi::<MockKem, TestDomain, 3>(
            &[9u8; 32],
            &[8u8; 32],
            &f.filler,
            &[None, Some(f.readers[1].public_key()), None],
            &vec![1, 2, 3],
            CONTEXT,
            AAD,
        )
        .unwrap();
        let mut bytes = f.envelope.as_bytes().to_vec();
        let at = |i: usize| HEADER_LEN + MockKem::EPK_LEN + i * SLOT_LEN;
        bytes[at(1)..at(2)].copy_from_slice(other.slot(1).unwrap());
        let spliced = MultiSealedNote::<MockKem, _>::parse(bytes).unwrap();
        assert_eq!(open(&f.readers[1], 1, &spliced), Err(OpenError::Aead));
    }

    #[test]
    fn reader_cannot_replace_the_payload() {
        // Reader 0 knows the content key and re-encrypts another note under it.
        let f = fixture();
        let payload = derive_payload::<MockKem, TestDomain>(
            &[7u8; 32],
            3,
            CONTEXT,
            &f.envelope.epk_parts(),
        );
        let ct = encrypt_note::<TestDomain>(&payload, &vec![4, 5, 6], AAD).unwrap();
        let mut bytes = f.envelope.as_bytes().to_vec();
        bytes.truncate(ct_start::<MockKem>(3));
        bytes.extend_from_slice(&ct);
        let replaced = MultiSealedNote::<MockKem, _>::parse(bytes).unwrap();
        assert_eq!(open(&f.readers[1], 1, &replaced), Err(OpenError::Aead));
    }

    #[test]
    fn duplicate_reader_opens_both_slots() {
        let reader = Recipient::<MockKem>::new([1u8; 32]);
        let envelope = seal_multi::<MockKem, TestDomain, 2>(
            &[9u8; 32],
            &[7u8; 32],
            &[[0xF0; SLOT_LEN]; 2],
            &[Some(reader.public_key()), Some(reader.public_key())],
            &vec![1, 2, 3],
            CONTEXT,
            AAD,
        )
        .unwrap();
        assert_ne!(envelope.slot(0), envelope.slot(1));
        for slot in 0..2 {
            assert_eq!(open(&reader, slot, &envelope), Ok(Some(vec![1, 2, 3])));
        }
    }

    #[test]
    fn other_context_or_domain_does_not_open() {
        let f = fixture();
        let other_context = open_slot::<MockKem, TestDomain, _>(
            &f.readers[0],
            0,
            &f.envelope,
            b"zone-b",
            AAD,
        );
        assert_eq!(other_context, Ok(None));

        struct OtherDomain;
        impl Domain for OtherDomain {
            type Error = core::convert::Infallible;
            type Note = Vec<u8>;

            const DOMAIN_TAG: &'static str = "sealring-test-other";

            fn encode_note(note: &Vec<u8>, out: &mut Vec<u8>) -> Result<(), Self::Error> {
                out.extend_from_slice(note);
                Ok(())
            }

            fn decode_note(bytes: &[u8]) -> Result<Vec<u8>, Self::Error> {
                Ok(bytes.to_vec())
            }
        }
        let other_domain = open_slot::<MockKem, OtherDomain, _>(
            &f.readers[0],
            0,
            &f.envelope,
            CONTEXT,
            AAD,
        );
        assert_eq!(other_domain, Ok(None));
    }

    #[test]
    fn wrong_aad_fails_after_the_commit_matches() {
        let f = fixture();
        let result = open_slot::<MockKem, TestDomain, _>(
            &f.readers[0],
            0,
            &f.envelope,
            CONTEXT,
            b"x",
        );
        assert_eq!(result, Err(OpenError::Aead));
    }

    #[test]
    fn single_byte_flip_never_opens_the_slot_it_reaches() {
        let f = fixture();
        let original = f.envelope.as_bytes();
        for i in 0..original.len() {
            let mut flipped = original.to_vec();
            flipped[i] ^= 0x01;
            let Ok(parsed) = MultiSealedNote::<MockKem, _>::parse(flipped) else {
                continue;
            };
            // Slots authenticate apart, so a flip inside one slot only has to
            // stop that slot; a flip in the header, epk, or ciphertext stops all.
            let flipped_slot = i
                .checked_sub(HEADER_LEN + MockKem::EPK_LEN)
                .map(|offset| offset / SLOT_LEN)
                .filter(|slot| *slot < 3);
            for (slot, reader) in (0u8..).zip(&f.readers) {
                if flipped_slot.is_some_and(|s| s != usize::from(slot)) {
                    continue;
                }
                let result = open(reader, slot, &parsed);
                assert!(
                    !matches!(result, Ok(Some(_))),
                    "byte {i} flip must not open"
                );
            }
        }
    }

    #[test]
    fn same_inputs_give_the_same_bytes() {
        assert_eq!(fixture().envelope.as_bytes(), fixture().envelope.as_bytes());
    }

    #[test]
    fn bad_inputs_fail_the_seal() {
        let reader = [1u8; 32];
        let seal = |content_key: &[u8; 32], context: &[u8]| {
            seal_multi::<MockKem, TestDomain, 1>(
                &[9u8; 32],
                content_key,
                &[[0u8; SLOT_LEN]],
                &[Some(&reader)],
                &vec![1],
                context,
                AAD,
            )
        };
        assert!(seal(&[7u8; 32], CONTEXT).is_ok());
        assert_eq!(seal(&[0u8; 32], CONTEXT).unwrap_err(), SealError);
        let long_context = vec![0u8; usize::from(u16::MAX) + 1];
        assert_eq!(seal(&[7u8; 32], &long_context).unwrap_err(), SealError);

        let empty = |fill: u8| {
            seal_multi::<MockKem, TestDomain, 2>(
                &[9u8; 32],
                &[7u8; 32],
                &[[fill; SLOT_LEN]; 2],
                &[Some(&reader), None],
                &vec![1],
                CONTEXT,
                AAD,
            )
        };
        assert!(empty(0xF0).is_ok());
        assert_eq!(empty(0).unwrap_err(), SealError);
        let nobody = seal_multi::<MockKem, TestDomain, 1>(
            &[9u8; 32],
            &[7u8; 32],
            &[[0xF0; SLOT_LEN]],
            &[None],
            &vec![1],
            CONTEXT,
            AAD,
        );
        assert_eq!(nobody.unwrap_err(), SealError);

        // MockKem's shared secret is `esk ^ pk`, so `esk == pk` gives zero.
        let zero_shared = seal_multi::<MockKem, TestDomain, 1>(
            &reader,
            &[7u8; 32],
            &[[0u8; SLOT_LEN]],
            &[Some(&reader)],
            &vec![1],
            CONTEXT,
            AAD,
        );
        assert_eq!(zero_shared.unwrap_err(), SealError);
    }

    #[test]
    fn dummy_matches_a_real_envelope_and_never_opens() {
        let f = fixture();
        let mut rng = ChaCha20Rng::seed_from_u64(5);
        let dummy = dummy_multi::<MockKem>(3, 3, &mut rng).unwrap();
        assert_eq!(dummy.as_bytes().len(), f.envelope.as_bytes().len());
        assert_eq!(
            dummy.as_bytes()[..HEADER_LEN],
            f.envelope.as_bytes()[..HEADER_LEN]
        );
        for slot in 0..3 {
            for reader in &f.readers {
                assert_eq!(open(reader, slot, &dummy), Ok(None));
            }
        }

        assert!(dummy_multi::<MockKem>(0, 3, &mut rng).is_err());
        assert!(dummy_multi::<MockKem>(MAX_SLOTS + 1, 3, &mut rng).is_err());
        assert!(dummy_multi::<MockKem>(1, MAX_CT_LEN - AEAD_TAG_LEN, &mut rng).is_ok());
        assert!(dummy_multi::<MockKem>(1, MAX_CT_LEN, &mut rng).is_err());
    }

    #[test]
    fn parse_rejects_bad_headers_and_lengths() {
        let good = fixture().envelope.as_bytes().to_vec();
        let parse = |bytes: Vec<u8>| MultiSealedNote::<MockKem, _>::parse(bytes).is_ok();
        let with = |i: usize, b: u8| {
            let mut bytes = good.clone();
            bytes[i] = b;
            bytes
        };
        assert!(parse(good.clone()));
        assert!(!parse(with(0, 1)));
        assert!(!parse(with(1, MockKem::KEM_ID ^ 1)));
        assert!(!parse(with(2, 0)));
        assert!(!parse(with(2, MAX_SLOTS + 1)));
        // Claiming a fourth slot leaves the ciphertext shorter than a tag.
        assert!(!parse(with(2, 4)));
        assert!(!parse(good[..good.len() - 4].to_vec()));
        assert!(!parse(good[..HEADER_LEN].to_vec()));
    }
}
