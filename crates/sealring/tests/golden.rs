#![cfg(feature = "test-helpers")]

use rand_chacha::ChaCha20Rng;
use rand_core::SeedableRng;
use sealring::{
    DeterministicKem,
    SLOT_LEN,
    seal,
    seal_multi,
    test_util::{
        MockKem,
        TestDomain,
    },
};

/// Note bytes shared by every adapter's golden vector.
const NOTE: [u8; 4] = [1, 2, 3, 4];

/// AAD bytes shared by every adapter's golden vector.
const AAD: &[u8] = b"golden-aad";

fn decode_hex(hex: &str) -> Vec<u8> {
    let hex = hex.trim();
    (0..hex.len())
        .step_by(2)
        .map(|i| {
            u8::from_str_radix(&hex[i..i + 2], 16).expect("golden vector is valid hex")
        })
        .collect()
}

fn encode_hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// Run-time context bound into every suite v2 golden vector: 28 bytes, the
/// length of an eez-member zone ID.
const CONTEXT: &[u8] = b"sealring-golden-zone-context";

/// Suite v2 envelope for the golden vectors: `NOTE` sealed under `esk` to
/// `[reader 0, reader 1, empty]` with content key `0x5a..`, filler bytes
/// `0xe0 + slot`, `CONTEXT`, and `AAD`. Every input is a constant, so another
/// implementation can rebuild the vector byte for byte.
fn v2_envelope<K: DeterministicKem>(
    esk: &K::SecretKey,
    readers: [&K::PublicKey; 2],
) -> Vec<u8> {
    seal_multi::<K, TestDomain, 3>(
        esk,
        &[0x5a; 32],
        &[[0xe0; SLOT_LEN], [0xe1; SLOT_LEN], [0xe2; SLOT_LEN]],
        &[Some(readers[0]), Some(readers[1]), None],
        &NOTE.to_vec(),
        CONTEXT,
        AAD,
    )
    .unwrap()
    .as_bytes()
    .to_vec()
}

/// Frozen suite v2 wire format for MockKem: esk `0x11..`, readers `0x42..`
/// and `0x43..`. A mismatch is a format break.
#[test]
fn v2_mockkem_matches_frozen_vector() {
    let envelope = v2_envelope::<MockKem>(&[0x11; 32], [&[0x42; 32], &[0x43; 32]]);
    let expected = decode_hex(include_str!("golden/v2_mockkem.hex"));
    assert_eq!(envelope, expected);
}

/// Frozen suite v1 wire format for MockKem, seeded from `ChaCha20Rng::seed_from_u64(0)`.
/// A mismatch is a format break.
#[test]
fn mockkem_matches_frozen_vector() {
    let recipient = [0x42u8; 32];
    let mut rng = ChaCha20Rng::seed_from_u64(0);

    let envelope =
        seal::<MockKem, TestDomain>(&recipient, &NOTE.to_vec(), AAD, &mut rng).unwrap();
    let expected = decode_hex(include_str!("golden/mockkem.hex"));
    assert_eq!(envelope.as_bytes(), expected.as_slice());
}

#[cfg(feature = "k256")]
mod golden_k256 {
    use rand_chacha::ChaCha20Rng;
    use rand_core::SeedableRng;
    use sealring::{
        K256,
        seal,
        test_util::TestDomain,
    };

    use super::{
        AAD,
        NOTE,
        decode_hex,
    };

    /// Frozen suite v2 wire format for k256: esk and the two reader secret
    /// keys are the scalars with every big-endian byte `0x11`, `0x42`, and
    /// `0x43`. A mismatch is a format break.
    #[test]
    fn v2_matches_frozen_vector() {
        let expected = decode_hex(include_str!("golden/v2_k256.hex"));
        assert_eq!(super::v2_k256(), expected);
    }

    /// Frozen suite v1 wire format for k256. A mismatch is a format break.
    #[test]
    fn matches_frozen_vector() {
        let mut rng = ChaCha20Rng::seed_from_u64(100);
        let pk = super::v1_k256_recipient(&mut rng).public_key();

        let envelope =
            seal::<K256, TestDomain>(&pk, &NOTE.to_vec(), AAD, &mut rng).unwrap();
        let expected = decode_hex(include_str!("golden/k256.hex"));
        assert_eq!(envelope.as_bytes(), expected.as_slice());
    }
}

#[cfg(feature = "x25519")]
mod golden_x25519 {
    use rand_chacha::ChaCha20Rng;
    use rand_core::SeedableRng;
    use sealring::{
        X25519,
        seal,
        test_util::TestDomain,
    };
    use x25519_dalek::{
        PublicKey,
        StaticSecret,
    };

    use super::{
        AAD,
        NOTE,
        decode_hex,
    };

    /// Frozen suite v1 wire format for x25519. A mismatch is a format break.
    #[test]
    fn matches_frozen_vector() {
        let mut rng = ChaCha20Rng::seed_from_u64(200);
        let sk = StaticSecret::random_from_rng(&mut rng);
        let pk = PublicKey::from(&sk);

        let envelope =
            seal::<X25519, TestDomain>(&pk, &NOTE.to_vec(), AAD, &mut rng).unwrap();
        let expected = decode_hex(include_str!("golden/x25519.hex"));
        assert_eq!(envelope.as_bytes(), expected.as_slice());
    }
}

#[cfg(feature = "grumpkin")]
mod golden_grumpkin {
    use ark_ec::{
        AffineRepr,
        CurveGroup,
    };
    use ark_ff::PrimeField;
    use ark_grumpkin::{
        Affine,
        Fr,
    };
    use rand_chacha::ChaCha20Rng;
    use rand_core::{
        CryptoRng,
        SeedableRng,
    };
    use sealring::{
        Grumpkin,
        seal,
        test_util::TestDomain,
    };

    use super::{
        AAD,
        NOTE,
        decode_hex,
    };

    fn keypair(rng: &mut impl CryptoRng) -> (Fr, Affine) {
        let mut bytes = [0u8; 64];
        rng.fill_bytes(&mut bytes);
        let sk = Fr::from_le_bytes_mod_order(&bytes);
        let pk = (Affine::generator() * sk).into_affine();
        (sk, pk)
    }

    /// Frozen suite v1 wire format for grumpkin. A mismatch is a format break.
    #[test]
    fn matches_frozen_vector() {
        let mut rng = ChaCha20Rng::seed_from_u64(300);
        let (_sk, pk) = keypair(&mut rng);

        let envelope =
            seal::<Grumpkin, TestDomain>(&pk, &NOTE.to_vec(), AAD, &mut rng).unwrap();
        let expected = decode_hex(include_str!("golden/grumpkin.hex"));
        assert_eq!(envelope.as_bytes(), expected.as_slice());
    }
}

#[cfg(feature = "xwing")]
mod golden_xwing {
    use rand_chacha::ChaCha20Rng;
    use rand_core::SeedableRng;
    use sealring::{
        Kem,
        XWing,
        adapters::xwing::XWingSecretKey,
        seal,
        test_util::TestDomain,
    };

    use super::{
        AAD,
        NOTE,
        decode_hex,
    };

    /// Frozen suite v2 wire format for xwing: esk and the two reader secret
    /// keys have the seeds with every byte `0x11`, `0x42`, and `0x43`. A
    /// mismatch is a format break.
    #[test]
    fn v2_matches_frozen_vector() {
        let expected = decode_hex(include_str!("golden/v2_xwing.hex"));
        assert_eq!(super::v2_xwing(), expected);
    }

    /// Frozen suite v1 wire format for xwing. A mismatch is a format break.
    #[test]
    fn matches_frozen_vector() {
        let mut rng = ChaCha20Rng::seed_from_u64(400);
        let pk = XWing::derive_pk(&XWingSecretKey::generate(&mut rng));

        let envelope =
            seal::<XWing, TestDomain>(&pk, &NOTE.to_vec(), AAD, &mut rng).unwrap();
        let expected = decode_hex(include_str!("golden/xwing.hex"));
        assert_eq!(envelope.as_bytes(), expected.as_slice());
    }
}

/// The recipient key the k256 suite v1 vector was frozen with: k256 0.14's
/// `SecretKey::generate_from_rng`, which reads the first 32 rng bytes as a
/// little-endian integer.
#[cfg(feature = "k256")]
fn v1_k256_recipient(rng: &mut impl rand_core::CryptoRng) -> k256::SecretKey {
    let mut bytes = [0u8; 32];
    rng.fill_bytes(&mut bytes);
    bytes.reverse();
    k256::SecretKey::from_slice(&bytes).expect("seed 100 draws a valid scalar")
}

/// The k256 suite v2 golden envelope; see `golden_k256::v2_matches_frozen_vector`.
#[cfg(feature = "k256")]
fn v2_k256() -> Vec<u8> {
    let sk = |byte| k256::SecretKey::from_slice(&[byte; 32]).unwrap();
    let readers = [sk(0x42).public_key(), sk(0x43).public_key()];
    v2_envelope::<sealring::K256>(&sk(0x11), [&readers[0], &readers[1]])
}

/// The xwing suite v2 golden envelope; see `golden_xwing::v2_matches_frozen_vector`.
#[cfg(feature = "xwing")]
fn v2_xwing() -> Vec<u8> {
    use sealring::{
        Kem,
        XWing,
        adapters::xwing::XWingSecretKey,
    };

    let sk = |byte| XWingSecretKey::from_seed(&[byte; 32]);
    let readers = [0x42, 0x43].map(|byte| XWing::derive_pk(&sk(byte)));
    v2_envelope::<XWing>(&sk(0x11), [&readers[0], &readers[1]])
}

/// Prints the current suite v1 wire-format hex for every adapter enabled in
/// this build. Run with the target adapter's feature on, for example
/// `cargo nextest run -p sealring --features k256,test-helpers,std --
/// --ignored golden_regen`, and paste the printed hex into
/// `tests/golden/<adapter>.hex`.
#[test]
#[ignore]
fn golden_regen() {
    let recipient = [0x42u8; 32];
    let mut rng = ChaCha20Rng::seed_from_u64(0);
    let envelope =
        seal::<MockKem, TestDomain>(&recipient, &NOTE.to_vec(), AAD, &mut rng).unwrap();
    println!("mockkem {}", encode_hex(envelope.as_bytes()));
    let envelope = v2_envelope::<MockKem>(&[0x11; 32], [&[0x42; 32], &[0x43; 32]]);
    println!("v2_mockkem {}", encode_hex(&envelope));
    #[cfg(feature = "k256")]
    println!("v2_k256 {}", encode_hex(&v2_k256()));
    #[cfg(feature = "xwing")]
    println!("v2_xwing {}", encode_hex(&v2_xwing()));

    #[cfg(feature = "k256")]
    {
        use sealring::K256;

        let mut rng = ChaCha20Rng::seed_from_u64(100);
        let pk = v1_k256_recipient(&mut rng).public_key();
        let envelope =
            seal::<K256, TestDomain>(&pk, &NOTE.to_vec(), AAD, &mut rng).unwrap();
        println!("k256 {}", encode_hex(envelope.as_bytes()));
    }

    #[cfg(feature = "x25519")]
    {
        use sealring::X25519;
        use x25519_dalek::{
            PublicKey,
            StaticSecret,
        };

        let mut rng = ChaCha20Rng::seed_from_u64(200);
        let sk = StaticSecret::random_from_rng(&mut rng);
        let pk = PublicKey::from(&sk);
        let envelope =
            seal::<X25519, TestDomain>(&pk, &NOTE.to_vec(), AAD, &mut rng).unwrap();
        println!("x25519 {}", encode_hex(envelope.as_bytes()));
    }

    #[cfg(feature = "grumpkin")]
    {
        use ark_ec::{
            AffineRepr,
            CurveGroup,
        };
        use ark_ff::PrimeField;
        use ark_grumpkin::{
            Affine,
            Fr,
        };
        use rand_core::Rng;
        use sealring::Grumpkin;

        let mut rng = ChaCha20Rng::seed_from_u64(300);
        let mut sk_bytes = [0u8; 64];
        rng.fill_bytes(&mut sk_bytes);
        let sk = Fr::from_le_bytes_mod_order(&sk_bytes);
        let pk = (Affine::generator() * sk).into_affine();
        let envelope =
            seal::<Grumpkin, TestDomain>(&pk, &NOTE.to_vec(), AAD, &mut rng).unwrap();
        println!("grumpkin {}", encode_hex(envelope.as_bytes()));
    }

    #[cfg(feature = "xwing")]
    {
        use sealring::{
            Kem,
            XWing,
            adapters::xwing::XWingSecretKey,
        };

        let mut rng = ChaCha20Rng::seed_from_u64(400);
        let pk = XWing::derive_pk(&XWingSecretKey::generate(&mut rng));
        let envelope =
            seal::<XWing, TestDomain>(&pk, &NOTE.to_vec(), AAD, &mut rng).unwrap();
        println!("xwing {}", encode_hex(envelope.as_bytes()));
    }
}
