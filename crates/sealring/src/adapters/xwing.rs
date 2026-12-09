//! X-Wing hybrid KEM, X25519 + ML-KEM-768, per
//! draft-connolly-cfrg-xwing-kem-11.

use core::fmt;

use hkdf::Hkdf;
use ml_kem::{
    Decapsulate,
    KeyExport,
    array::Array,
    ml_kem_768,
};
use rand_core::CryptoRng;
use sha2::Sha256;
use sha3::{
    Digest,
    Sha3_256,
};
use shake::{
    ExtendableOutput,
    Shake256,
    Update,
    XofReader,
};
use x25519_dalek::{
    PublicKey,
    SharedSecret,
    StaticSecret,
};
use zeroize::{
    Zeroize,
    ZeroizeOnDrop,
    Zeroizing,
};

use crate::kem::{
    DeterministicKem,
    Kem,
};

/// Wire ciphertext: `ct_M (1088) || ct_X (32)`.
const XWING_EPK_LEN: usize = 1120;
/// Encoded public key: `pk_M (1184) || pk_X (32)`.
const XWING_PK_LEN: usize = 1216;
/// Decapsulation key: the seed the draft-11 key is defined as.
const XWING_SEED_LEN: usize = 32;
/// Combiner domain separator, `5c2e2f2f5e5c`.
const XWING_LABEL: [u8; 6] = *b"\\.//^\\";
/// HKDF-SHA256 salt for the `eseed` of each slot of a suite v2 envelope.
const SALT_ESEED: &[u8] = b"sealring/v2/eseed";

/// Draft-11 `eseed`: ML-KEM's `m`, then the X25519 ephemeral secret.
type Eseed = [[u8; 32]; 2];

const X25519_LEN: usize = 32;
const ML_KEM_CT_LEN: usize = XWING_EPK_LEN - X25519_LEN;
const ML_KEM_PK_LEN: usize = XWING_PK_LEN - X25519_LEN;

/// `2^255 - 19`, little-endian.
const P25519: [u8; X25519_LEN] = {
    let mut p = [0xff; X25519_LEN];
    p[0] = 0xed;
    p[31] = 0x7f;
    p
};

/// The canonical X25519 u-coordinates of order dividing 8 on the curve or its
/// twist: `0`, `1`, the two order-8 points and `p - 1`. Any clamped scalar
/// maps them to `0`.
const LOW_ORDER_X25519: [[u8; X25519_LEN]; 5] = [
    [0; X25519_LEN],
    {
        let mut u = [0; X25519_LEN];
        u[0] = 1;
        u
    },
    [
        0xe0, 0xeb, 0x7a, 0x7c, 0x3b, 0x41, 0xb8, 0xae, 0x16, 0x56, 0xe3, 0xfa, 0xf1,
        0x9f, 0xc4, 0x6a, 0xda, 0x09, 0x8d, 0xeb, 0x9c, 0x32, 0xb1, 0xfd, 0x86, 0x62,
        0x05, 0x16, 0x5f, 0x49, 0xb8, 0x00,
    ],
    [
        0x5f, 0x9c, 0x95, 0xbc, 0xa3, 0x50, 0x8c, 0x24, 0xb1, 0xd0, 0xb1, 0x55, 0x9c,
        0x83, 0xef, 0x5b, 0x04, 0x44, 0x5c, 0xc4, 0x58, 0x1c, 0x8e, 0x86, 0xd8, 0x22,
        0x4e, 0xdd, 0xd0, 0x9f, 0x11, 0x57,
    ],
    {
        let mut u = P25519;
        u[0] -= 1;
        u
    },
];

// The wire sizes are fixed by draft-11; an upstream parameter change must
// fail the build rather than the wire format.
const _: () = {
    assert!(size_of::<ml_kem_768::Ciphertext>() + X25519_LEN == XWING_EPK_LEN);
    assert!(
        size_of::<ml_kem::Key<ml_kem_768::EncapsulationKey>>() + X25519_LEN
            == XWING_PK_LEN
    );
    assert!(size_of::<ml_kem::Seed>() == 64);
    assert!(matches!(XWING_LABEL, [0x5c, 0x2e, 0x2f, 0x2f, 0x5e, 0x5c]));
};

const fn assert_zeroize_on_drop<T: ZeroizeOnDrop>() {}

// The upstream types that hold secrets here wipe themselves only while their
// `zeroize` feature is on; a manifest that drops it fails the build here.
// `Shake256Reader` wipes under the same feature as `Shake256` but has no
// marker of its own.
const _: () = {
    assert_zeroize_on_drop::<Sha3_256>();
    assert_zeroize_on_drop::<Shake256>();
    assert_zeroize_on_drop::<ml_kem_768::DecapsulationKey>();
    assert_zeroize_on_drop::<StaticSecret>();
    assert_zeroize_on_drop::<SharedSecret>();
};

/// X-Wing KEM. Three checks draft-11 does not make: public key import rejects
/// a non-canonical `pk_X` (`u >= p`) and a low-order `pk_X`, and `decap`
/// rejects a low-order `ct_X`. Every key that imports encapsulates exactly as
/// draft-11 does.
pub struct XWing;

/// X-Wing encapsulation key.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct XWingPublicKey {
    public_key_ml_kem: ml_kem_768::EncapsulationKey,
    public_key_x25519: PublicKey,
}

impl XWingPublicKey {
    /// The 1216-byte draft-11 encoding, `pk_M || pk_X`.
    pub fn to_bytes(&self) -> [u8; XWING_PK_LEN] {
        debug_assert!(is_canonical_x25519(self.public_key_x25519.as_bytes()));
        let mut bytes = [0u8; XWING_PK_LEN];
        let (pk_m, pk_x) = bytes.split_at_mut(ML_KEM_PK_LEN);
        pk_m.copy_from_slice(&self.public_key_ml_kem.to_bytes());
        pk_x.copy_from_slice(self.public_key_x25519.as_bytes());
        bytes
    }
}

/// Parses the draft-11 encoding. Rejects a wrong length, an ML-KEM key that
/// fails the FIPS 203 modulus check, a non-canonical X25519 key (`u >= p`),
/// whose bytes no honest recipient binds into the KDF, and a low-order X25519
/// key, whose shared secret is public.
impl TryFrom<&[u8]> for XWingPublicKey {
    type Error = Error;

    fn try_from(bytes: &[u8]) -> Result<Self, Error> {
        let (pk_m, pk_x) = bytes.split_first_chunk::<ML_KEM_PK_LEN>().ok_or(Error)?;
        let pk_x: [u8; X25519_LEN] = pk_x.try_into().map_err(|_| Error)?;
        if !is_canonical_x25519(&pk_x) || LOW_ORDER_X25519.contains(&pk_x) {
            return Err(Error);
        }
        let public_key_ml_kem =
            ml_kem_768::EncapsulationKey::new(Array::cast_from_core(pk_m))
                .map_err(|_| Error)?;
        Ok(Self {
            public_key_ml_kem,
            public_key_x25519: PublicKey::from(pk_x),
        })
    }
}

/// X-Wing decapsulation key: the 32-byte seed, plus its expansion cached so
/// a scan does not re-run key generation per envelope (draft-11 §5.5.1).
pub struct XWingSecretKey {
    seed: Zeroizing<[u8; XWING_SEED_LEN]>,
    secret_key_ml_kem: ml_kem_768::DecapsulationKey,
    secret_key_x25519: StaticSecret,
    public_key_x25519: PublicKey,
}

// Every secret field above zeroes itself on drop.
impl ZeroizeOnDrop for XWingSecretKey {}

impl XWingSecretKey {
    /// Expands `seed` as draft-11 `expandDecapsulationKey` does.
    pub fn from_seed(seed: &[u8; XWING_SEED_LEN]) -> Self {
        let mut expansion = Shake256::default();
        expansion.update(seed);
        let mut expansion = expansion.finalize_xof();
        let mut seed_ml_kem = Zeroizing::new(ml_kem::Seed::default());
        let mut secret_x25519 = Zeroizing::new([0u8; X25519_LEN]);
        expansion.read(seed_ml_kem.as_mut_slice());
        expansion.read(secret_x25519.as_mut_slice());

        // Both constructors take their seed by value; those stack copies are
        // not wiped.
        let secret_key_x25519 = StaticSecret::from(*secret_x25519);
        Self {
            seed: Zeroizing::new(*seed),
            secret_key_ml_kem: ml_kem_768::DecapsulationKey::from_seed(*seed_ml_kem),
            public_key_x25519: PublicKey::from(&secret_key_x25519),
            secret_key_x25519,
        }
    }

    /// Draws a fresh seed from `rng`.
    pub fn generate(rng: &mut impl CryptoRng) -> Self {
        let mut seed = Zeroizing::new([0u8; XWING_SEED_LEN]);
        rng.fill_bytes(seed.as_mut_slice());
        Self::from_seed(&seed)
    }

    /// The seed, the form a wallet persists.
    pub fn seed(&self) -> &[u8; XWING_SEED_LEN] {
        &self.seed
    }
}

/// X-Wing combiner output, zeroized on drop.
pub struct XWingSharedSecret(Zeroizing<[u8; 32]>);

impl AsRef<[u8]> for XWingSharedSecret {
    fn as_ref(&self) -> &[u8] {
        self.0.as_slice()
    }
}

impl Zeroize for XWingSharedSecret {
    fn zeroize(&mut self) {
        self.0.zeroize();
    }
}

/// Error returned when bytes are not a valid X-Wing public key.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Error;

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "invalid x-wing public key")
    }
}

impl core::error::Error for Error {}

impl Kem for XWing {
    type PublicKey = XWingPublicKey;
    type SecretKey = XWingSecretKey;
    type Epk = [u8; XWING_EPK_LEN];
    type EncodedPk = [u8; XWING_PK_LEN];
    type SharedSecret = XWingSharedSecret;

    const KEM_ID: u8 = 0x04;
    const EPK_LEN: usize = XWING_EPK_LEN;
    // ML-KEM has no ciphertext that several recipients can share.
    const SHARED_EPK_LEN: usize = 0;
    const SLOT_EPK_LEN: usize = XWING_EPK_LEN;
    const ENCODED_PK_LEN: usize = XWING_PK_LEN;

    /// Draws the 64-byte draft-11 `eseed` from `rng`.
    fn encap(
        rng: &mut impl CryptoRng,
        to: &Self::PublicKey,
    ) -> (Self::Epk, Self::SharedSecret) {
        let mut eseed = Zeroizing::new(Eseed::default());
        rng.fill_bytes(eseed.as_flattened_mut());
        encap_derand(to, &eseed)
    }

    /// The X25519 leg runs first: it is cheap, and whether `ct_X` is
    /// low-order is public, so returning early leaks nothing.
    fn decap(sk: &Self::SecretKey, epk: &[u8]) -> Option<Self::SharedSecret> {
        let (ct_m, ct_x) = split_ciphertext(epk)?;
        let shared_x25519 = sk.secret_key_x25519.diffie_hellman(&PublicKey::from(*ct_x));
        if !shared_x25519.was_contributory() {
            return None;
        }
        let shared_ml_kem = Zeroizing::new(
            sk.secret_key_ml_kem
                .decapsulate(Array::cast_from_core(ct_m)),
        );
        Some(XWingSharedSecret(combine(
            &shared_ml_kem,
            shared_x25519.as_bytes(),
            ct_x,
            sk.public_key_x25519.as_bytes(),
        )))
    }

    fn derive_pk(sk: &Self::SecretKey) -> Self::PublicKey {
        XWingPublicKey {
            public_key_ml_kem: sk.secret_key_ml_kem.encapsulation_key().clone(),
            public_key_x25519: sk.public_key_x25519,
        }
    }

    fn encode_pk(pk: &Self::PublicKey) -> Self::EncodedPk {
        pk.to_bytes()
    }
}

impl DeterministicKem for XWing {
    fn generate_sk(rng: &mut impl CryptoRng) -> Self::SecretKey {
        XWingSecretKey::generate(rng)
    }

    /// Slot `i` is draft-11 `EncapsulateDerand` under `eseed_i`, which
    /// HKDF-SHA256 derives from the seed of `esk` with info `lp(i)`. An
    /// empty slot encapsulates to the public key of `esk`, so it carries a
    /// real ciphertext; that public key itself must never reach the wire.
    /// Nobody opens an empty slot, so its shared secret is never computed.
    fn encap_multi(
        esk: &Self::SecretKey,
        recipients: &[Option<&Self::PublicKey>],
        epk: &mut [u8],
        shared: &mut [Option<Self::SharedSecret>],
    ) {
        assert_eq!(epk.len(), recipients.len() * XWING_EPK_LEN);
        assert_eq!(shared.len(), recipients.len());
        assert!(recipients.len() <= usize::from(u8::MAX) + 1);

        // Derived only when a slot is empty.
        let mut own = None;
        let eseeds = Hkdf::<Sha256>::new(Some(SALT_ESEED), esk.seed());
        let slots = recipients
            .iter()
            .zip(epk.chunks_exact_mut(XWING_EPK_LEN))
            .zip(shared);
        for (slot, ((recipient, ct), secret)) in (0..=u8::MAX).zip(slots) {
            let mut eseed = Zeroizing::new(Eseed::default());
            eseeds
                .expand(&[0, 1, slot], eseed.as_flattened_mut())
                .expect("an eseed is within the HKDF-SHA256 output bound");
            *secret = match recipient {
                Some(pk) => {
                    let (slot_ct, slot_secret) = encap_derand(pk, &eseed);
                    ct.copy_from_slice(&slot_ct);
                    Some(slot_secret)
                }
                None => {
                    let own = own.get_or_insert_with(|| Self::derive_pk(esk));
                    ct.copy_from_slice(&DerandCiphertext::new(own, &eseed).ct);
                    None
                }
            };
        }
    }
}

/// Draft-11 `EncapsulateDerand`.
fn encap_derand(
    to: &XWingPublicKey,
    eseed: &Eseed,
) -> ([u8; XWING_EPK_LEN], XWingSharedSecret) {
    let DerandCiphertext {
        ct,
        ct_x,
        shared_ml_kem,
        ephemeral,
    } = DerandCiphertext::new(to, eseed);
    let shared_x25519 = ephemeral.diffie_hellman(&to.public_key_x25519);
    let shared = combine(
        &shared_ml_kem,
        shared_x25519.as_bytes(),
        ct_x.as_bytes(),
        to.public_key_x25519.as_bytes(),
    );
    (ct, XWingSharedSecret(shared))
}

/// Draft-11 `EncapsulateDerand` up to its ciphertext, with what the combiner
/// still needs to turn it into a shared secret.
struct DerandCiphertext {
    /// `ct_M || ct_X`.
    ct: [u8; XWING_EPK_LEN],
    ct_x: PublicKey,
    shared_ml_kem: Zeroizing<ml_kem::SharedKey>,
    ephemeral: StaticSecret,
}

impl DerandCiphertext {
    fn new(to: &XWingPublicKey, [m, secret_x25519]: &Eseed) -> Self {
        let (ct_m, shared_ml_kem) = to
            .public_key_ml_kem
            .encapsulate_deterministic(Array::cast_from_core(m));
        let shared_ml_kem = Zeroizing::new(shared_ml_kem);
        // Taken by value; that stack copy is not wiped.
        let ephemeral = StaticSecret::from(*secret_x25519);
        let ct_x = PublicKey::from(&ephemeral);

        let mut ct = [0u8; XWING_EPK_LEN];
        let (ct_m_slot, ct_x_slot) = ct.split_at_mut(ML_KEM_CT_LEN);
        ct_m_slot.copy_from_slice(&ct_m);
        ct_x_slot.copy_from_slice(ct_x.as_bytes());
        Self {
            ct,
            ct_x,
            shared_ml_kem,
            ephemeral,
        }
    }
}

/// Splits a wire ciphertext into `ct_M` and `ct_X`, or `None` for a wrong
/// length.
fn split_ciphertext(ct: &[u8]) -> Option<(&[u8; ML_KEM_CT_LEN], &[u8; X25519_LEN])> {
    let (ct_m, ct_x) = ct.split_first_chunk()?;
    Some((ct_m, ct_x.try_into().ok()?))
}

/// Draft-11 combiner: `SHA3-256(ss_M || ss_X || ct_X || pk_X || label)`.
/// Each part is absorbed in place and the digest lands in a zeroizing
/// buffer. The 134 input bytes fit one SHA3-256 block.
fn combine(
    shared_ml_kem: &[u8],
    shared_x25519: &[u8; X25519_LEN],
    ciphertext_x25519: &[u8; X25519_LEN],
    public_x25519: &[u8; X25519_LEN],
) -> Zeroizing<[u8; 32]> {
    let mut hasher = Sha3_256::new();
    for part in [
        shared_ml_kem,
        shared_x25519,
        ciphertext_x25519,
        public_x25519,
        &XWING_LABEL,
    ] {
        Update::update(&mut hasher, part);
    }
    let mut shared = Zeroizing::new([0u8; 32]);
    hasher.finalize_into(Array::cast_from_core_mut(&mut shared));
    shared
}

/// Whether little-endian `u` is below `p`, the only encoding X25519 produces.
fn is_canonical_x25519(u: &[u8; X25519_LEN]) -> bool {
    u.iter().rev().lt(P25519.iter().rev())
}
