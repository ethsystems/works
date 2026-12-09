#[cfg(not(feature = "std"))]
use alloc::vec::Vec;
#[cfg(feature = "std")]
use std::vec::Vec;

use k256::{
    AffinePoint,
    ProjectivePoint,
    elliptic_curve::{
        BatchNormalize,
        point::AffineCoordinates,
        sec1::ToSec1Point,
    },
};
use rand_core::CryptoRng;
use zeroize::Zeroize;

use crate::{
    kem::{
        DeterministicKem,
        Kem,
    },
    scan::SCAN_CHUNK,
};

/// Byte length of a SEC1-compressed secp256k1 point.
const K256_EPK_LEN: usize = 33;

/// secp256k1 ECDH KEM. Epk and encoded public key are SEC1-compressed
/// points; identity and off-curve points are rejected by SEC1 decoding.
pub struct K256;

/// secp256k1 ECDH output, reduced to a fixed-size byte string.
pub struct K256SharedSecret([u8; 32]);

impl AsRef<[u8]> for K256SharedSecret {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

impl Zeroize for K256SharedSecret {
    fn zeroize(&mut self) {
        self.0.zeroize();
    }
}

impl Drop for K256SharedSecret {
    fn drop(&mut self) {
        self.zeroize();
    }
}

impl Kem for K256 {
    type PublicKey = k256::PublicKey;
    type SecretKey = k256::SecretKey;
    type Epk = [u8; K256_EPK_LEN];
    type EncodedPk = [u8; K256_EPK_LEN];
    type SharedSecret = K256SharedSecret;

    const KEM_ID: u8 = 0x01;
    const EPK_LEN: usize = K256_EPK_LEN;
    const ENCODED_PK_LEN: usize = K256_EPK_LEN;

    fn encap(
        rng: &mut impl CryptoRng,
        to: &Self::PublicKey,
    ) -> (Self::Epk, Self::SharedSecret) {
        let esk = Self::generate_sk(rng);
        let epk = Self::encode_pk(&esk.public_key());
        let shared = k256::ecdh::diffie_hellman(esk.to_nonzero_scalar(), to.as_affine());
        (epk, K256SharedSecret((*shared.raw_secret_bytes()).into()))
    }

    fn decap(sk: &Self::SecretKey, epk: &[u8]) -> Option<Self::SharedSecret> {
        let pk = k256::PublicKey::from_sec1_bytes(epk).ok()?;
        let shared = k256::ecdh::diffie_hellman(sk.to_nonzero_scalar(), pk.as_affine());
        Some(K256SharedSecret((*shared.raw_secret_bytes()).into()))
    }

    fn derive_pk(sk: &Self::SecretKey) -> Self::PublicKey {
        sk.public_key()
    }

    fn encode_pk(pk: &Self::PublicKey) -> Self::EncodedPk {
        let sec1 = pk.to_sec1_bytes();
        let mut epk = [0u8; K256_EPK_LEN];
        epk.copy_from_slice(&sec1);
        epk
    }

    fn decap_batch(
        sk: &Self::SecretKey,
        epks: &[&[u8]],
        out: &mut [Option<Self::SharedSecret>],
    ) {
        let scalar = sk.to_nonzero_scalar();
        for (epks, out) in epks.chunks(SCAN_CHUNK).zip(out.chunks_mut(SCAN_CHUNK)) {
            let mut indices = [0usize; SCAN_CHUNK];
            let mut points = PointScratch([ProjectivePoint::IDENTITY; SCAN_CHUNK]);
            let mut valid = 0usize;

            for (i, (epk, slot)) in epks.iter().zip(out.iter_mut()).enumerate() {
                *slot = None;
                let Ok(pk) = k256::PublicKey::from_sec1_bytes(epk) else {
                    continue;
                };
                indices[valid] = i;
                points.0[valid] =
                    ProjectivePoint::from(*pk.as_affine()) * scalar.as_ref();
                valid += 1;
            }

            // One field inversion for the whole chunk instead of one per point.
            let affines = AffineScratch(ProjectivePoint::batch_normalize(&points.0));
            for (idx, affine) in indices[..valid].iter().zip(&affines.0[..valid]) {
                out[*idx] = Some(shared_from(affine));
            }
        }
    }
}

impl DeterministicKem for K256 {
    fn generate_sk(rng: &mut impl CryptoRng) -> Self::SecretKey {
        // k256's own sampler, fed from the caller's rng: 32 big-endian bytes,
        // redrawn while zero or not below the group order.
        let mut bytes = k256::FieldBytes::default();
        let sk = loop {
            rng.fill_bytes(&mut bytes);
            if let Ok(sk) = k256::SecretKey::from_bytes(&bytes) {
                break sk;
            }
        };
        bytes.as_mut_slice().zeroize();
        sk
    }

    fn encap_multi(
        esk: &Self::SecretKey,
        recipients: &[Option<&Self::PublicKey>],
        epk: &mut [u8],
        shared: &mut [Option<Self::SharedSecret>],
    ) {
        assert_eq!(epk.len(), K256_EPK_LEN);
        assert_eq!(shared.len(), recipients.len());
        let scalar = esk.to_nonzero_scalar();
        // Point 0 is the ephemeral public key and the rest are the shared
        // points, so one field inversion normalizes all of them.
        let mut points = PointScratch(Vec::with_capacity(recipients.len() + 1));
        points.0.push(ProjectivePoint::GENERATOR * scalar.as_ref());
        for pk in recipients.iter().flatten() {
            points
                .0
                .push(ProjectivePoint::from(*pk.as_affine()) * scalar.as_ref());
        }
        let affines =
            AffineScratch(ProjectivePoint::batch_normalize(points.0.as_slice()));

        epk.copy_from_slice(affines.0[0].to_sec1_point(true).as_bytes());
        let mut shared_points = affines.0[1..].iter();
        for (recipient, secret) in recipients.iter().zip(shared) {
            *secret = recipient.map(|_| {
                shared_from(
                    shared_points
                        .next()
                        .expect("one shared point per present recipient"),
                )
            });
        }
    }
}

/// The ECDH output of a normalized shared point: its x-coordinate.
fn shared_from(affine: &AffinePoint) -> K256SharedSecret {
    let mut x = affine.x();
    let shared = K256SharedSecret(x.into());
    x.as_mut_slice().zeroize();
    shared
}

/// Projective shared points, overwritten with the identity on drop.
struct PointScratch<S: AsMut<[ProjectivePoint]>>(S);

impl<S: AsMut<[ProjectivePoint]>> Drop for PointScratch<S> {
    fn drop(&mut self) {
        self.0.as_mut().fill(ProjectivePoint::IDENTITY);
        core::hint::black_box(self.0.as_mut());
    }
}

/// Normalized shared points, overwritten with the identity on drop.
struct AffineScratch<S: AsMut<[AffinePoint]>>(S);

impl<S: AsMut<[AffinePoint]>> Drop for AffineScratch<S> {
    fn drop(&mut self) {
        self.0.as_mut().fill(AffinePoint::IDENTITY);
        core::hint::black_box(self.0.as_mut());
    }
}
