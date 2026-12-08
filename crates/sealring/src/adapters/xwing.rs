//! X-Wing hybrid KEM, X25519 + ML-KEM-768, per
//! draft-connolly-cfrg-xwing-kem-11.

use core::fmt;

use ml_kem::{
    Decapsulate,
    Encapsulate,
    KeyExport,
    array::Array,
    ml_kem_768,
};
use rand_core::CryptoRng;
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
    EphemeralSecret,
    PublicKey,
    SharedSecret,
    StaticSecret,
};
use zeroize::{
    Zeroize,
    ZeroizeOnDrop,
    Zeroizing,
};

use crate::kem::Kem;

/// Wire ciphertext: `ct_M (1088) || ct_X (32)`.
const XWING_EPK_LEN: usize = 1120;
/// Encoded public key: `pk_M (1184) || pk_X (32)`.
const XWING_PK_LEN: usize = 1216;
/// Decapsulation key: the seed the draft-11 key is defined as.
const XWING_SEED_LEN: usize = 32;
/// Combiner domain separator, `5c2e2f2f5e5c`.
const XWING_LABEL: [u8; 6] = *b"\\.//^\\";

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

// Every secret this module holds or passes through wipes itself; a feature
// that stops forwarding `zeroize` fails the build here. `Shake256Reader`
// zeroes in its `Drop` too, but upstream gives it no marker to check.
const _: () = {
    assert_zeroize_on_drop::<Sha3_256>();
    assert_zeroize_on_drop::<ml_kem_768::DecapsulationKey>();
    assert_zeroize_on_drop::<StaticSecret>();
    assert_zeroize_on_drop::<EphemeralSecret>();
    assert_zeroize_on_drop::<SharedSecret>();
    assert_zeroize_on_drop::<XWingSecretKey>();
};

/// X-Wing KEM. `encap` and `decap` reject non-contributory X25519 results,
/// which draft-11 does not, so a low-order `ct_X` or `pk_X` never seals or
/// opens a note.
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
/// fails the FIPS 203 modulus check, and a non-canonical X25519 key
/// (`u >= p`), whose bytes no honest recipient binds into the KDF.
impl TryFrom<&[u8]> for XWingPublicKey {
    type Error = Error;

    fn try_from(bytes: &[u8]) -> Result<Self, Error> {
        let (pk_m, pk_x) = bytes.split_first_chunk::<ML_KEM_PK_LEN>().ok_or(Error)?;
        let pk_x: [u8; X25519_LEN] = pk_x.try_into().map_err(|_| Error)?;
        if !is_canonical_x25519(&pk_x) {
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

/// The `Epk` encoding: an encapsulation ciphertext, or an encoded public
/// key. Only its bytes are exposed.
pub struct XWingEncoding(Encoding);

enum Encoding {
    Ciphertext([u8; XWING_EPK_LEN]),
    PublicKey([u8; XWING_PK_LEN]),
}

impl AsRef<[u8]> for XWingEncoding {
    fn as_ref(&self) -> &[u8] {
        match &self.0 {
            Encoding::Ciphertext(bytes) => bytes,
            Encoding::PublicKey(bytes) => bytes,
        }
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
    type Epk = XWingEncoding;
    type SharedSecret = XWingSharedSecret;

    const KEM_ID: u8 = 0x04;
    const EPK_LEN: usize = XWING_EPK_LEN;

    /// Draws ML-KEM's `m` and then the X25519 ephemeral from `rng`, the
    /// draft-11 `eseed[0..32] || eseed[32..64]` order. A non-contributory
    /// X25519 result yields the all-zero secret, which `seal` rejects.
    fn encap(
        rng: &mut impl CryptoRng,
        to: &Self::PublicKey,
    ) -> (Self::Epk, Self::SharedSecret) {
        let (ct_m, shared_ml_kem) = to.public_key_ml_kem.encapsulate_with_rng(rng);
        let shared_ml_kem = Zeroizing::new(shared_ml_kem);
        let ephemeral = EphemeralSecret::random_from_rng(rng);
        let ct_x = PublicKey::from(&ephemeral);
        let shared_x25519 = ephemeral.diffie_hellman(&to.public_key_x25519);

        let mut ct = [0u8; XWING_EPK_LEN];
        let (ct_m_slot, ct_x_slot) = ct.split_at_mut(ML_KEM_CT_LEN);
        ct_m_slot.copy_from_slice(&ct_m);
        ct_x_slot.copy_from_slice(ct_x.as_bytes());
        debug_assert!(
            split_ciphertext(&ct)
                .is_some_and(|(m, x)| m == ct_m.as_slice() && x == ct_x.as_bytes())
        );

        let shared = if shared_x25519.was_contributory() {
            combine(
                &shared_ml_kem,
                shared_x25519.as_bytes(),
                ct_x.as_bytes(),
                to.public_key_x25519.as_bytes(),
            )
        } else {
            [0u8; 32]
        };
        (
            XWingEncoding(Encoding::Ciphertext(ct)),
            XWingSharedSecret(Zeroizing::new(shared)),
        )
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
        Some(XWingSharedSecret(Zeroizing::new(combine(
            &shared_ml_kem,
            shared_x25519.as_bytes(),
            ct_x,
            sk.public_key_x25519.as_bytes(),
        ))))
    }

    fn derive_pk(sk: &Self::SecretKey) -> Self::PublicKey {
        XWingPublicKey {
            public_key_ml_kem: sk.secret_key_ml_kem.encapsulation_key().clone(),
            public_key_x25519: sk.public_key_x25519,
        }
    }

    fn encode_pk(pk: &Self::PublicKey) -> Self::Epk {
        XWingEncoding(Encoding::PublicKey(pk.to_bytes()))
    }
}

/// Splits a wire ciphertext into `ct_M` and `ct_X`, or `None` for a wrong
/// length.
fn split_ciphertext(ct: &[u8]) -> Option<(&[u8; ML_KEM_CT_LEN], &[u8; X25519_LEN])> {
    let (ct_m, ct_x) = ct.split_first_chunk()?;
    Some((ct_m, ct_x.try_into().ok()?))
}

/// Draft-11 combiner: `SHA3-256(ss_M || ss_X || ct_X || pk_X || label)`.
/// Each part is absorbed in place, so no buffer copies the secrets. The 134
/// input bytes fit one SHA3-256 block.
fn combine(
    shared_ml_kem: &[u8],
    shared_x25519: &[u8; X25519_LEN],
    ciphertext_x25519: &[u8; X25519_LEN],
    public_x25519: &[u8; X25519_LEN],
) -> [u8; 32] {
    Sha3_256::new()
        .chain_update(shared_ml_kem)
        .chain_update(shared_x25519)
        .chain_update(ciphertext_x25519)
        .chain_update(public_x25519)
        .chain_update(XWING_LABEL)
        .finalize()
        .into()
}

/// Whether little-endian `u` is below `p`, the only encoding X25519 produces.
fn is_canonical_x25519(u: &[u8; X25519_LEN]) -> bool {
    u.iter().rev().lt(P25519.iter().rev())
}
