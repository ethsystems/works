use rand_core::CryptoRng;
use zeroize::Zeroize;

/// Curve-generic key-encapsulation mechanism.
pub trait Kem {
    /// Recipient long-term public key.
    type PublicKey;

    /// Recipient long-term secret key. The crate borrows it; storage
    /// hygiene is the consumer's responsibility.
    type SecretKey;

    /// Ephemeral public key carried in the envelope alongside the ciphertext.
    type Epk: AsRef<[u8]>;

    /// Recipient public key in the byte form suite v1 binds into the KDF
    /// info. Its length can differ from `EPK_LEN`.
    type EncodedPk: AsRef<[u8]>;

    /// Per-envelope KEM output fed into HKDF, viewed as the bytes the KDF
    /// extracts from. The crate calls [`Zeroize::zeroize`] on every value it
    /// owns once that value has been consumed.
    type SharedSecret: Zeroize + AsRef<[u8]>;

    /// Wire identifier for this KEM, carried in the envelope header.
    const KEM_ID: u8;

    /// Byte length of `Epk`.
    const EPK_LEN: usize;

    /// Leading bytes of `Epk` that every reader slot of a suite v2 envelope
    /// shares. The default suits a Diffie-Hellman KEM, whose one ephemeral
    /// key serves every reader.
    const SHARED_EPK_LEN: usize = Self::EPK_LEN;

    /// Trailing bytes of `Epk` that a suite v2 envelope carries once per
    /// reader slot. `SHARED_EPK_LEN + SLOT_EPK_LEN` must equal `EPK_LEN`.
    const SLOT_EPK_LEN: usize = 0;

    /// Byte length of `EncodedPk`.
    const ENCODED_PK_LEN: usize;

    /// Encapsulates a fresh shared secret to `to`, returning the ephemeral
    /// public key and the shared secret.
    fn encap(
        rng: &mut impl CryptoRng,
        to: &Self::PublicKey,
    ) -> (Self::Epk, Self::SharedSecret);

    /// Decapsulates `epk` under `sk`.
    ///
    /// Returns `None` for invalid points and for non-contributory results,
    /// for example the all-zero X25519 output produced by a low-order point.
    fn decap(sk: &Self::SecretKey, epk: &[u8]) -> Option<Self::SharedSecret>;

    /// Derives the public key belonging to `sk`.
    ///
    /// [`Recipient`](crate::Recipient) calls this so the secret key that
    /// decapsulates and the public key bound into the KDF always come from
    /// the same keypair. An adapter proves its implementation with
    /// `conformance_derive_pk_agrees` from the `test-helpers` suite.
    fn derive_pk(sk: &Self::SecretKey) -> Self::PublicKey;

    /// Encodes `pk` as `EncodedPk`.
    fn encode_pk(pk: &Self::PublicKey) -> Self::EncodedPk;

    /// Decapsulates a batch of ephemeral keys, one output slot per input.
    ///
    /// The default is a scalar loop over [`decap`](Self::decap); adapters
    /// that can batch field inversions override this.
    fn decap_batch(
        sk: &Self::SecretKey,
        epks: &[&[u8]],
        out: &mut [Option<Self::SharedSecret>],
    ) {
        for (epk, slot) in epks.iter().zip(out) {
            *slot = Self::decap(sk, epk);
        }
    }
}

/// A [`Kem`] that encapsulates to several recipients as a pure function of
/// an ephemeral secret key the caller holds.
///
/// Anyone who holds that key reproduces the same epk bytes and shared
/// secrets, which is what [`seal_multi`](crate::seal_multi) needs to stay a
/// pure function of its inputs.
pub trait DeterministicKem: Kem {
    /// Draws a secret key from `rng`.
    fn generate_sk(rng: &mut impl CryptoRng) -> Self::SecretKey;

    /// Encapsulates under `esk` to each recipient.
    ///
    /// Writes `epk_shared | epk_0 | .. | epk_{n-1}` to `epk`:
    /// [`SHARED_EPK_LEN`](Kem::SHARED_EPK_LEN) bytes, then
    /// [`SLOT_EPK_LEN`](Kem::SLOT_EPK_LEN) bytes per recipient. Recipient `i`
    /// decapsulates `epk_shared | epk_i`. `shared[i]` gets the shared secret
    /// of a `Some` recipient, or `None` when the exchange fails, and `None`
    /// for a `None` recipient, whose `epk_i` must still look like a real
    /// one.
    ///
    /// The default is for a Diffie-Hellman KEM: `epk` is the encoded public
    /// key of `esk`, and each secret comes from [`decap`](Kem::decap) against
    /// the encoded recipient key. A KEM with a per-slot part must override
    /// it, and so may one that can batch field inversions. An adapter proves
    /// its override with `conformance_encap_multi_agrees` from the
    /// `test-helpers` suite.
    ///
    /// # Panics
    ///
    /// When `epk` is not `SHARED_EPK_LEN + recipients.len() * SLOT_EPK_LEN`
    /// bytes long, or `shared.len() != recipients.len()`.
    fn encap_multi(
        esk: &Self::SecretKey,
        recipients: &[Option<&Self::PublicKey>],
        epk: &mut [u8],
        shared: &mut [Option<Self::SharedSecret>],
    ) {
        const {
            assert!(
                Self::SLOT_EPK_LEN == 0 && Self::ENCODED_PK_LEN == Self::EPK_LEN,
                "a kem with a per-slot epk part must override encap_multi"
            );
        };
        assert_eq!(epk.len(), Self::EPK_LEN);
        assert_eq!(shared.len(), recipients.len());
        epk.copy_from_slice(Self::encode_pk(&Self::derive_pk(esk)).as_ref());
        for (recipient, secret) in recipients.iter().zip(shared) {
            *secret =
                recipient.and_then(|pk| Self::decap(esk, Self::encode_pk(pk).as_ref()));
        }
    }
}
