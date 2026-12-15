//! Test helpers: a toy KEM and domain, and a conformance suite adapters
//! should run against their own keys.

use core::convert::Infallible;

#[cfg(not(feature = "std"))]
use alloc::{
    vec,
    vec::Vec,
};
#[cfg(feature = "std")]
use std::{
    vec,
    vec::Vec,
};

use rand_core::CryptoRng;
use zeroize::Zeroize;

use crate::{
    domain::Domain,
    kem::{
        DeterministicKem,
        Kem,
    },
};

/// Toy KEM: XORs a random 32-byte epk against the peer's 32-byte key.
/// Public and secret keys share a representation, so the same 32 bytes
/// used as `to` in `encap` must be passed as `sk` in `decap` to recover the
/// matching shared secret. Not cryptographically meaningful.
pub struct MockKem;

/// `MockKem`'s shared secret: the XOR of the epk and the peer's key.
pub struct MockSharedSecret([u8; 32]);

impl AsRef<[u8]> for MockSharedSecret {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

impl Zeroize for MockSharedSecret {
    fn zeroize(&mut self) {
        self.0.zeroize();
    }
}

impl Drop for MockSharedSecret {
    fn drop(&mut self) {
        self.zeroize();
    }
}

fn xor32(a: &[u8; 32], b: &[u8; 32]) -> [u8; 32] {
    let mut out = [0u8; 32];
    for i in 0..32 {
        out[i] = a[i] ^ b[i];
    }
    out
}

impl Kem for MockKem {
    type PublicKey = [u8; 32];
    type SecretKey = [u8; 32];
    type Epk = [u8; 32];
    type EncodedPk = [u8; 32];
    type SharedSecret = MockSharedSecret;

    const KEM_ID: u8 = 0xFF;
    const EPK_LEN: usize = 32;
    const ENCODED_PK_LEN: usize = 32;

    fn encap(
        rng: &mut impl CryptoRng,
        to: &Self::PublicKey,
    ) -> (Self::Epk, Self::SharedSecret) {
        let mut epk = [0u8; 32];
        rng.fill_bytes(&mut epk);
        let shared = xor32(&epk, to);
        (epk, MockSharedSecret(shared))
    }

    fn decap(sk: &Self::SecretKey, epk: &[u8]) -> Option<Self::SharedSecret> {
        let epk: &[u8; 32] = epk.try_into().ok()?;
        Some(MockSharedSecret(xor32(epk, sk)))
    }

    fn derive_pk(sk: &Self::SecretKey) -> Self::PublicKey {
        *sk
    }

    fn encode_pk(pk: &Self::PublicKey) -> Self::EncodedPk {
        *pk
    }
}

impl DeterministicKem for MockKem {
    fn generate_sk(rng: &mut impl CryptoRng) -> Self::SecretKey {
        let mut sk = [0u8; 32];
        rng.fill_bytes(&mut sk);
        sk
    }
}

/// Toy domain: notes are raw bytes, tag `"sealring-test"`.
pub struct TestDomain;

impl Domain for TestDomain {
    type Error = Infallible;
    type Note = Vec<u8>;

    const DOMAIN_TAG: &'static str = "sealring-test";

    fn encode_note(note: &Self::Note, out: &mut Vec<u8>) -> Result<(), Self::Error> {
        out.extend_from_slice(note);
        Ok(())
    }

    fn decode_note(bytes: &[u8]) -> Result<Self::Note, Self::Error> {
        Ok(bytes.to_vec())
    }
}

/// Asserts that decapsulating structurally invalid epk byte strings under
/// `sk` yields `None`: the empty string, and lengths shorter and longer
/// than `K::EPK_LEN`.
pub fn conformance_garbage_fails<K: Kem>(sk: &K::SecretKey) {
    assert!(K::decap(sk, &[]).is_none(), "empty epk must fail decap");
    let too_short = vec![0xAAu8; K::EPK_LEN.saturating_sub(1)];
    assert!(
        K::decap(sk, &too_short).is_none(),
        "short epk must fail decap"
    );
    let too_long = vec![0xAAu8; K::EPK_LEN + 1];
    assert!(
        K::decap(sk, &too_long).is_none(),
        "long epk must fail decap"
    );
}

/// Asserts every byte string in `cases` (known low-order, identity, or
/// otherwise non-contributory points) fails to decapsulate under `sk`.
pub fn conformance_low_order_fails<K: Kem>(sk: &K::SecretKey, cases: &[&[u8]]) {
    for case in cases {
        assert!(
            K::decap(sk, case).is_none(),
            "non-contributory epk must fail decap"
        );
    }
}

/// Asserts `encap`/`decap` agree: the shared secret produced by
/// encapsulating to `pk` matches the one produced by decapsulating under
/// the matching `sk`.
pub fn conformance_roundtrip<K: Kem>(
    rng: &mut impl CryptoRng,
    pk: &K::PublicKey,
    sk: &K::SecretKey,
) {
    let (epk, expected) = K::encap(rng, pk);
    let actual = K::decap(sk, epk.as_ref()).expect("matching sk must decap");
    assert_eq!(expected.as_ref(), actual.as_ref());
}

/// Asserts `derive_pk` reproduces `pk` from `sk`, the property
/// [`Recipient`](crate::Recipient) rests on: a keypair it builds binds the
/// same public key into the KDF that the sender sealed to. An adapter that
/// gets this wrong turns every note addressed to `sk` into a commit
/// mismatch, which the receive path reads as "not mine".
pub fn conformance_derive_pk_agrees<K: Kem>(pk: &K::PublicKey, sk: &K::SecretKey) {
    assert_eq!(
        K::encode_pk(&K::derive_pk(sk)).as_ref(),
        K::encode_pk(pk).as_ref(),
        "derive_pk must reproduce the public key belonging to sk"
    );
    assert_eq!(K::encode_pk(pk).as_ref().len(), K::ENCODED_PK_LEN);
}

/// Asserts that [`DeterministicKem::encap_multi`] gives the encoded public
/// key of `esk`, no secret for an empty slot, and for each reader the secret
/// that reader's own [`Kem::decap`] recovers from that key. A KEM with a
/// per-slot epk part must give the same, real epk bytes on every call instead,
/// and distinct ones to the same reader in two slots.
pub fn conformance_encap_multi_agrees<K: DeterministicKem>(
    esk: &K::SecretKey,
    readers: [&K::SecretKey; 2],
) {
    let pks = readers.map(K::derive_pk);
    let recipients = [Some(&pks[0]), None, Some(&pks[1]), Some(&pks[0])];
    let mut epk = vec![0u8; K::SHARED_EPK_LEN + 4 * K::SLOT_EPK_LEN];
    let mut shared = [const { None }; 4];
    K::encap_multi(esk, &recipients, &mut epk, &mut shared);
    let mut again = vec![0u8; epk.len()];
    K::encap_multi(esk, &recipients, &mut again, &mut [const { None }; 4]);
    assert_eq!(epk, again, "encap_multi must be deterministic");
    if K::SLOT_EPK_LEN == 0 {
        assert_eq!(
            epk,
            K::encode_pk(&K::derive_pk(esk)).as_ref(),
            "encap_multi must return the public key of esk"
        );
    }
    assert!(
        shared[1].is_none(),
        "an empty slot must get no shared secret"
    );
    let (epk_shared, slot_epks) = epk.split_at(K::SHARED_EPK_LEN);
    let slot_epk = |slot| &slot_epks[slot * K::SLOT_EPK_LEN..][..K::SLOT_EPK_LEN];
    assert!(K::SLOT_EPK_LEN == 0 || slot_epk(1).iter().any(|&b| b != 0));
    assert!(
        K::SLOT_EPK_LEN == 0 || slot_epk(0) != slot_epk(3),
        "each slot must draw its own ephemeral randomness"
    );
    for (slot, sk) in [(0, readers[0]), (2, readers[1]), (3, readers[0])] {
        let expected = K::decap(sk, &[epk_shared, slot_epk(slot)].concat())
            .expect("a reader must decap the epk");
        let secret = shared[slot]
            .as_ref()
            .expect("a present reader must get a shared secret");
        assert_eq!(secret.as_ref(), expected.as_ref());
    }
}
