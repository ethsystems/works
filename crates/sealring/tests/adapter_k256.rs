#![cfg(all(feature = "k256", feature = "test-helpers"))]

use rand_chacha::ChaCha20Rng;
use rand_core::SeedableRng;
use sealring::{
    DeterministicKem,
    K256,
    Recipient,
    SLOT_LEN,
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

/// SEC1 encoding of the point at infinity; decap rejects it.
const IDENTITY_EPK: &[u8] = &[0x00];

#[test]
fn conformance_suite() {
    let mut rng = ChaCha20Rng::seed_from_u64(11);
    let sk = K256::generate_sk(&mut rng);
    let pk = sk.public_key();

    conformance_garbage_fails::<K256>(&sk);
    conformance_low_order_fails::<K256>(&sk, &[IDENTITY_EPK]);
    conformance_roundtrip::<K256>(&mut rng, &pk, &sk);
    conformance_derive_pk_agrees::<K256>(&pk, &sk);
    let readers = [K256::generate_sk(&mut rng), K256::generate_sk(&mut rng)];
    conformance_encap_multi_agrees::<K256>(&sk, [&readers[0], &readers[1]]);
}

#[test]
fn seal_open_round_trips() {
    let mut rng = ChaCha20Rng::seed_from_u64(22);
    let me = Recipient::<K256>::new(K256::generate_sk(&mut rng));
    let note = vec![1u8, 2, 3, 4, 5];
    let aad = b"k256-adapter-aad";

    let envelope =
        seal::<K256, TestDomain>(me.public_key(), &note, aad, &mut rng).unwrap();
    let opened = open::<K256, TestDomain, _>(&me, &envelope, aad).unwrap();

    assert_eq!(opened, Some(note));
}

#[test]
fn seal_multi_open_slot_round_trips() {
    let mut rng = ChaCha20Rng::seed_from_u64(33);
    let readers = [
        Recipient::<K256>::new(K256::generate_sk(&mut rng)),
        Recipient::<K256>::new(K256::generate_sk(&mut rng)),
    ];
    let note = vec![1u8, 2, 3, 4, 5];
    let (context, aad) = (b"k256-zone", b"k256-adapter-aad");

    let envelope = seal_multi::<K256, TestDomain, 3>(
        &K256::generate_sk(&mut rng),
        &[7u8; 32],
        &[[0xF0u8; SLOT_LEN]; 3],
        &[
            Some(readers[0].public_key()),
            None,
            Some(readers[1].public_key()),
        ],
        &note,
        context,
        aad,
    )
    .unwrap();

    for (reader, own) in readers.iter().zip([0u8, 2]) {
        for slot in 0..3 {
            let opened =
                open_slot::<K256, TestDomain, _>(reader, slot, &envelope, context, aad);
            assert_eq!(opened, Ok((slot == own).then(|| note.clone())));
        }
    }
}
