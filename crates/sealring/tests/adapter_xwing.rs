#![cfg(all(feature = "xwing", feature = "test-helpers"))]

use std::convert::Infallible;

use rand_chacha::ChaCha20Rng;
use rand_core::{
    Rng,
    SeedableRng,
    TryCryptoRng,
    TryRng,
};
use sealring::{
    DeterministicKem,
    Kem,
    MAX_SLOTS,
    MultiSealedNote,
    OpenError,
    Recipient,
    SLOT_LEN,
    Scanner,
    XWing,
    adapters::xwing::{
        XWingPublicKey,
        XWingSecretKey,
    },
    dummy_multi,
    open,
    open_slot,
    seal,
    seal_multi,
    test_util::{
        TestDomain,
        conformance_derive_pk_agrees,
        conformance_encap_multi_agrees,
        conformance_garbage_fails,
        conformance_low_order_fails,
        conformance_roundtrip,
    },
};
use zeroize::Zeroize;

const PK_LEN: usize = 1216;
const X25519_LEN: usize = 32;

/// X25519 low-order u-coordinates, the list `adapter_x25519.rs` uses. The
/// first five are canonical (`u < p`); `p` and `p + 1` are not.
const CANONICAL_LOW_ORDER: [&str; 5] = [
    "0000000000000000000000000000000000000000000000000000000000000000",
    "0100000000000000000000000000000000000000000000000000000000000000",
    "e0eb7a7c3b41b8ae1656e3faf19fc46ada098deb9c32b1fd866205165f49b800",
    "5f9c95bca3508c24b1d0b1559c83ef5b04445cc4581c8e86d8224eddd09f1157",
    "ecffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f",
];
const NON_CANONICAL_LOW_ORDER: [&str; 2] = [
    "edffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f",
    "eeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f",
];

fn decode_hex(hex: &str) -> Vec<u8> {
    (0..hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).expect("vector is valid hex"))
        .collect()
}

fn u_coordinate(hex: &str) -> [u8; X25519_LEN] {
    decode_hex(hex)
        .try_into()
        .expect("u-coordinate is 32 bytes")
}

/// Returns a real encoded public key with its X25519 half replaced by `u`.
fn public_key_bytes_with_x25519(u: &[u8; X25519_LEN]) -> [u8; PK_LEN] {
    let mut rng = ChaCha20Rng::seed_from_u64(7);
    let mut bytes = XWing::derive_pk(&XWingSecretKey::generate(&mut rng)).to_bytes();
    bytes[PK_LEN - X25519_LEN..].copy_from_slice(u);
    bytes
}

fn parse_with_x25519(u: &[u8; X25519_LEN]) -> Result<XWingPublicKey, ()> {
    XWingPublicKey::try_from(public_key_bytes_with_x25519(u).as_slice()).map_err(|_| ())
}

/// Hands out exactly the bytes it holds and panics on any other request, so
/// a KAT fails if the adapter draws randomness in another amount or shape.
struct ReplayRng<'a>(&'a [u8]);

impl TryRng for ReplayRng<'_> {
    type Error = Infallible;

    fn try_next_u32(&mut self) -> Result<u32, Infallible> {
        panic!("encap must draw bytes, not words")
    }

    fn try_next_u64(&mut self) -> Result<u64, Infallible> {
        panic!("encap must draw bytes, not words")
    }

    fn try_fill_bytes(&mut self, dst: &mut [u8]) -> Result<(), Infallible> {
        let (head, tail) = self.0.split_at(dst.len());
        dst.copy_from_slice(head);
        self.0 = tail;
        Ok(())
    }
}

impl TryCryptoRng for ReplayRng<'_> {}

/// Appendix C of draft-connolly-cfrg-xwing-kem-11, through the public API:
/// key generation, encapsulation driven by the vector's `eseed`, and
/// decapsulation.
#[test]
fn xwing_matches_draft_11_vectors() {
    let vectors = include_str!("golden/xwing-kat.hex");
    assert_eq!(vectors.lines().count(), 3);
    for line in vectors.lines() {
        let fields: Vec<Vec<u8>> = line.split(' ').map(decode_hex).collect();
        let [seed, pk, eseed, ct, ss] = fields.as_slice() else {
            panic!("vector line has five fields");
        };

        let sk = XWingSecretKey::from_seed(seed.as_slice().try_into().unwrap());
        let derived = XWing::derive_pk(&sk);
        assert_eq!(derived.to_bytes().as_slice(), pk.as_slice());
        let imported = XWingPublicKey::try_from(pk.as_slice()).unwrap();
        assert_eq!(imported, derived);

        let mut rng = ReplayRng(eseed);
        let (epk, shared) = XWing::encap(&mut rng, &imported);
        assert!(rng.0.is_empty(), "encap must draw all 64 eseed bytes");
        assert_eq!(epk.as_ref(), ct.as_slice());
        assert_eq!(shared.as_ref(), ss.as_slice());

        let mut opened = XWing::decap(&sk, ct).unwrap();
        assert_eq!(opened.as_ref(), ss.as_slice());
        opened.zeroize();
        assert_eq!(opened.as_ref(), [0; 32]);
    }
}

#[test]
fn xwing_conformance_suite() {
    let mut rng = ChaCha20Rng::seed_from_u64(11);
    let sk = XWingSecretKey::generate(&mut rng);
    let pk = XWing::derive_pk(&sk);

    conformance_garbage_fails::<XWing>(&sk);
    conformance_roundtrip::<XWing>(&mut rng, &pk, &sk);
    conformance_derive_pk_agrees::<XWing>(&pk, &sk);
    let readers = [XWing::generate_sk(&mut rng), XWing::generate_sk(&mut rng)];
    conformance_encap_multi_agrees::<XWing>(&sk, [&readers[0], &readers[1]]);

    // A real ct_M, which would decapsulate fine, so `None` comes from the
    // low-order ct_X alone.
    let (epk, _) = XWing::encap(&mut rng, &pk);
    let ct_m = &epk.as_ref()[..XWing::EPK_LEN - X25519_LEN];
    let cases: Vec<Vec<u8>> = CANONICAL_LOW_ORDER
        .iter()
        .chain(&NON_CANONICAL_LOW_ORDER)
        .map(|u| [ct_m, &u_coordinate(u)].concat())
        .collect();
    let cases: Vec<&[u8]> = cases.iter().map(Vec::as_slice).collect();
    conformance_low_order_fails::<XWing>(&sk, &cases);
}

#[test]
fn xwing_public_key_import_rejects_bad_encodings() {
    let valid = public_key_bytes_with_x25519(&[9; X25519_LEN]);
    let parsed = XWingPublicKey::try_from(valid.as_slice()).unwrap();
    assert_eq!(parsed.to_bytes(), valid);

    let short = XWingPublicKey::try_from(&valid[..PK_LEN - 1]).unwrap_err();
    assert_eq!(short.to_string(), "invalid x-wing public key");
    // Too short for the ML-KEM half too.
    assert!(XWingPublicKey::try_from(&valid[..PK_LEN - X25519_LEN - 1]).is_err());
    assert!(XWingPublicKey::try_from(&[][..]).is_err());
    assert!(
        XWingPublicKey::try_from([valid.as_slice(), &[0]].concat().as_slice()).is_err()
    );

    // First ML-KEM coefficient 0xfff, above q = 3329.
    let mut bad_ml_kem = valid;
    bad_ml_kem[0] = 0xff;
    bad_ml_kem[1] |= 0x0f;
    assert!(XWingPublicKey::try_from(bad_ml_kem.as_slice()).is_err());
}

#[test]
fn xwing_public_key_import_requires_canonical_x25519() {
    let p = u_coordinate(NON_CANONICAL_LOW_ORDER[0]);
    // `p - 1` is low-order, so the largest key that imports is `p - 2`.
    let mut p_minus_2 = p;
    p_minus_2[0] -= 2;
    let mut p_plus_1 = p;
    p_plus_1[0] += 1;
    let mut two_255_minus_1 = [0xff; X25519_LEN];
    two_255_minus_1[31] = 0x7f;

    assert!(parse_with_x25519(&p).is_err());
    assert!(parse_with_x25519(&p_plus_1).is_err());
    assert!(parse_with_x25519(&two_255_minus_1).is_err());
    assert!(parse_with_x25519(&p_minus_2).is_ok());

    // `p`'s low byte is 0xed, so a comparison that forgot to start from the
    // high byte still gets the four cases above right. These two do not.
    let mut high_bit_low_byte = [0u8; X25519_LEN];
    high_bit_low_byte[31] = 0x80;
    assert!(parse_with_x25519(&high_bit_low_byte).is_err());
    let mut canonical_high_low_byte = [0u8; X25519_LEN];
    canonical_high_low_byte[0] = 0xff;
    assert!(parse_with_x25519(&canonical_high_low_byte).is_ok());
}

#[test]
fn xwing_public_key_import_rejects_low_order_x25519() {
    for u in CANONICAL_LOW_ORDER.iter().chain(&NON_CANONICAL_LOW_ORDER) {
        assert!(parse_with_x25519(&u_coordinate(u)).is_err(), "{u}");
    }
}

#[test]
fn xwing_secret_key_keeps_its_seed() {
    let seed = [0x5a; 32];
    assert_eq!(XWingSecretKey::from_seed(&seed).seed(), &seed);

    let mut drawn = [0u8; 32];
    ChaCha20Rng::seed_from_u64(44).fill_bytes(&mut drawn);
    let generated = XWingSecretKey::generate(&mut ChaCha20Rng::seed_from_u64(44));
    assert_eq!(generated.seed(), &drawn);
    assert_eq!(
        XWing::derive_pk(&generated),
        XWing::derive_pk(&XWingSecretKey::from_seed(&drawn))
    );
}

#[test]
fn xwing_seal_open_round_trips() {
    let mut rng = ChaCha20Rng::seed_from_u64(22);
    let me = Recipient::<XWing>::new(XWingSecretKey::generate(&mut rng));
    let note = vec![1u8, 2, 3, 4, 5];
    let aad = b"xwing-adapter-test";

    let envelope =
        seal::<XWing, TestDomain>(me.public_key(), &note, aad, &mut rng).unwrap();
    assert_eq!(
        open::<XWing, TestDomain, _>(&me, &envelope, aad).unwrap(),
        Some(note)
    );
}

#[test]
fn xwing_scanner_finds_its_note_among_foreign_ones() {
    let mut rng = ChaCha20Rng::seed_from_u64(66);
    let me = Recipient::<XWing>::new(XWingSecretKey::generate(&mut rng));
    let stranger = XWing::derive_pk(&XWingSecretKey::generate(&mut rng));
    let aad = b"xwing-scan-aad";

    let envelopes: Vec<_> = (0..10u8)
        .map(|i| {
            let to = if i == 6 { me.public_key() } else { &stranger };
            seal::<XWing, TestDomain>(to, &vec![i], aad, &mut rng).unwrap()
        })
        .collect();

    let found: Vec<_> = Scanner::<XWing, TestDomain>::new(me)
        .scan(&envelopes, aad)
        .collect();
    assert_eq!(found, vec![(6, Ok(vec![6]))]);
}

const SLOTS: usize = MAX_SLOTS as usize;
const MULTI_CONTEXT: &[u8] = b"xwing-zone";
const MULTI_AAD: &[u8] = b"xwing-multi-aad";

struct MultiFixture {
    esk: XWingSecretKey,
    /// `readers[i]` holds slot `i`; every fourth slot is empty.
    readers: [Option<Recipient<XWing>>; SLOTS],
    note: Vec<u8>,
    envelope: MultiSealedNote<XWing, Vec<u8>>,
}

fn multi_fixture() -> MultiFixture {
    let mut rng = ChaCha20Rng::seed_from_u64(88);
    let esk = XWing::generate_sk(&mut rng);
    let readers: [_; SLOTS] = core::array::from_fn(|slot| {
        (slot % 4 != 3).then(|| Recipient::new(XWing::generate_sk(&mut rng)))
    });
    let note = vec![1u8, 2, 3, 4, 5];
    let envelope = seal_multi::<XWing, TestDomain, SLOTS>(
        &esk,
        &[7u8; 32],
        &[[0xF0u8; SLOT_LEN]; SLOTS],
        &readers
            .each_ref()
            .map(|reader| reader.as_ref().map(Recipient::public_key)),
        &note,
        MULTI_CONTEXT,
        MULTI_AAD,
    )
    .unwrap();
    MultiFixture {
        esk,
        readers,
        note,
        envelope,
    }
}

fn open_multi(
    reader: &Recipient<XWing>,
    slot: u8,
    envelope: &MultiSealedNote<XWing, Vec<u8>>,
) -> Result<Option<Vec<u8>>, OpenError> {
    open_slot::<XWing, TestDomain, _>(reader, slot, envelope, MULTI_CONTEXT, MULTI_AAD)
}

#[test]
fn xwing_seal_multi_opens_at_every_filled_slot_and_no_other() {
    let f = multi_fixture();
    let stranger = Recipient::<XWing>::new(XWingSecretKey::from_seed(&[0x99; 32]));
    for slot in 0..MAX_SLOTS {
        assert_eq!(open_multi(&stranger, slot, &f.envelope), Ok(None));
        for (own, reader) in (0u8..).zip(&f.readers) {
            let Some(reader) = reader else { continue };
            let expected = (slot == own).then(|| f.note.clone());
            assert_eq!(open_multi(reader, slot, &f.envelope), Ok(expected));
        }
    }
}

#[test]
fn xwing_seal_multi_gives_every_slot_its_own_ciphertext() {
    let f = multi_fixture();
    let ct_len = f.note.len() + 16;
    assert_eq!(
        f.envelope.as_bytes().len(),
        3 + SLOTS * (XWing::EPK_LEN + SLOT_LEN) + 32 + ct_len
    );
    assert!(f.envelope.epk().is_empty());
    assert_eq!(f.envelope.slot_epk(MAX_SLOTS), None);

    let slot_epks: Vec<&[u8]> = (0..MAX_SLOTS)
        .map(|slot| f.envelope.slot_epk(slot).unwrap())
        .collect();
    for (slot, slot_epk) in slot_epks.iter().enumerate() {
        assert_eq!(slot_epk.len(), XWing::EPK_LEN);
        assert!(!slot_epks[..slot].contains(slot_epk));
    }

    // An empty slot encapsulates to the public key of esk, which stays off
    // the wire.
    let esk_pk = XWing::derive_pk(&f.esk).to_bytes();
    let has = |part: &[u8]| f.envelope.as_bytes().windows(part.len()).any(|w| w == part);
    assert!(!has(&esk_pk[..PK_LEN - X25519_LEN]));
    assert!(!has(&esk_pk[PK_LEN - X25519_LEN..]));
}

#[test]
fn xwing_open_slot_fails_when_another_slot_epk_changes() {
    let f = multi_fixture();
    let reader = f.readers[0].as_ref().unwrap();
    let mut bytes = f.envelope.as_bytes().to_vec();
    // The first byte of slot 1's epk part.
    bytes[3 + XWing::EPK_LEN + SLOT_LEN] ^= 1;
    let tampered = MultiSealedNote::<XWing, _>::parse(bytes).unwrap();
    assert_eq!(open_multi(reader, 0, &tampered), Err(OpenError::Aead));
}

#[test]
fn xwing_dummy_multi_matches_a_real_envelope_and_never_opens() {
    let f = multi_fixture();
    let mut rng = ChaCha20Rng::seed_from_u64(89);
    let dummy = dummy_multi::<XWing>(MAX_SLOTS, f.note.len(), &mut rng).unwrap();
    assert_eq!(dummy.as_bytes().len(), f.envelope.as_bytes().len());
    assert_eq!(dummy.as_bytes()[..3], f.envelope.as_bytes()[..3]);
    let reader = f.readers[0].as_ref().unwrap();
    for slot in 0..MAX_SLOTS {
        assert_eq!(open_multi(reader, slot, &dummy), Ok(None));
        // Each slot carries a real ciphertext, which random bytes would not
        // be: an X25519 public key never sets its top bit.
        let slot_epk = dummy.slot_epk(slot).unwrap();
        assert!(slot_epk.iter().any(|&b| b != 0));
        assert_eq!(slot_epk[XWing::EPK_LEN - 1] & 0x80, 0);
    }
}

#[test]
fn xwing_seal_multi_with_no_empty_slot_opens_at_every_slot() {
    let mut rng = ChaCha20Rng::seed_from_u64(90);
    let readers = [(); 2].map(|()| Recipient::<XWing>::new(XWing::generate_sk(&mut rng)));
    let note = vec![9u8, 8, 7];
    let envelope = seal_multi::<XWing, TestDomain, 2>(
        &XWing::generate_sk(&mut rng),
        &[7u8; 32],
        &[[0xF0u8; SLOT_LEN]; 2],
        &readers.each_ref().map(|reader| Some(reader.public_key())),
        &note,
        MULTI_CONTEXT,
        MULTI_AAD,
    )
    .unwrap();
    for (own, reader) in (0u8..).zip(&readers) {
        for slot in 0..2 {
            let expected = (slot == own).then(|| note.clone());
            assert_eq!(open_multi(reader, slot, &envelope), Ok(expected));
        }
    }
}

#[test]
fn xwing_open_slot_gives_none_for_a_slot_moved_with_its_epk() {
    let f = multi_fixture();
    let reader = f.readers[0].as_ref().unwrap();
    let mut bytes = f.envelope.as_bytes().to_vec();
    let stride = XWing::EPK_LEN + SLOT_LEN;
    // `epk_0 | slot_0` over `epk_1 | slot_1`.
    bytes.copy_within(3..3 + stride, 3 + stride);
    let moved = MultiSealedNote::<XWing, _>::parse(bytes).unwrap();
    assert_eq!(open_multi(reader, 1, &moved), Ok(None));
}
