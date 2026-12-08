#![cfg(feature = "test-helpers")]
//! Zero-allocation guarantee for the scan miss path: a counting global
//! allocator turns "this hot path does not allocate" into an assertion.

use std::{
    alloc::{
        GlobalAlloc,
        Layout,
        System,
    },
    cell::Cell,
};

use rand_chacha::ChaCha20Rng;
use rand_core::SeedableRng;
use sealring::{
    Recipient,
    Scanner,
    test_util::{
        MockKem,
        TestDomain,
    },
};

// Per-thread state, so allocations made by other test threads or by the
// harness itself never land in a measured window. Both use `const`
// initializers and have no destructor, so reading them inside the allocator
// never allocates and never fails.
thread_local! {
    static ARMED: Cell<bool> = const { Cell::new(false) };
    static ALLOCATIONS: Cell<usize> = const { Cell::new(0) };
}

struct Counting;

unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if ARMED.get() {
            ALLOCATIONS.set(ALLOCATIONS.get() + 1);
        }
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[global_allocator]
static GLOBAL: Counting = Counting;

/// Runs `measured` and returns its output with the number of allocations it
/// made. Only the calling thread is counted, so `measured` must not hand its
/// work to another thread.
fn count_allocations<R>(measured: impl FnOnce() -> R) -> (R, usize) {
    ALLOCATIONS.set(0);
    ARMED.set(true);
    let output = measured();
    ARMED.set(false);
    (output, ALLOCATIONS.get())
}

/// Stops the harness from going silent: if the counter misses an allocation,
/// every "allocates nothing" assertion below passes vacuously.
#[test]
fn count_allocations_counts_one_box_as_one() {
    let (boxed, count) = count_allocations(|| Box::new(7u64));
    assert_eq!(*boxed, 7);
    assert_eq!(count, 1);
}

#[test]
fn scan_miss_path_allocates_nothing() {
    let recipient = [1u8; 32];
    let stranger = [2u8; 32];
    let aad = b"scan-alloc-aad";
    let mut rng = ChaCha20Rng::seed_from_u64(99);

    let envelopes: Vec<_> = (0..200)
        .map(|i| {
            sealring::seal::<MockKem, TestDomain>(
                &stranger,
                &vec![(i % 256) as u8],
                aad,
                &mut rng,
            )
            .unwrap()
        })
        .collect();
    let refs: Vec<_> = envelopes.iter().collect();

    let mut scanner = Scanner::<MockKem, TestDomain>::new(Recipient::new(recipient));

    let (results, count) =
        count_allocations(|| scanner.scan(refs, aad).collect::<Vec<_>>());

    assert!(results.is_empty());
    assert_eq!(count, 0, "scan miss path must not allocate");
}

/// The k256 adapter overrides `decap_batch`, so it needs its own assertion
/// that the batched miss path stays allocation-free.
#[cfg(feature = "k256")]
#[test]
fn k256_scan_miss_path_allocates_nothing() {
    use k256::{
        SecretKey,
        elliptic_curve::Generate,
    };
    use sealring::K256;

    let aad = b"scan-alloc-k256-aad";
    let mut rng = ChaCha20Rng::seed_from_u64(77);

    let recipient = Recipient::<K256>::new(SecretKey::generate_from_rng(&mut rng));
    let stranger_pk = SecretKey::generate_from_rng(&mut rng).public_key();

    let envelopes: Vec<_> = (0..200)
        .map(|i| {
            sealring::seal::<K256, TestDomain>(
                &stranger_pk,
                &vec![(i % 256) as u8],
                aad,
                &mut rng,
            )
            .unwrap()
        })
        .collect();
    let refs: Vec<_> = envelopes.iter().collect();

    let mut scanner = Scanner::<K256, TestDomain>::new(recipient);

    let (results, count) =
        count_allocations(|| scanner.scan(refs.iter().copied(), aad).collect::<Vec<_>>());

    assert!(results.is_empty());
    assert_eq!(count, 0, "k256 scan miss path must not allocate");
}

/// X-Wing's ML-KEM keys box their halves, so the miss path needs its own
/// proof that decapsulation allocates nothing.
#[cfg(feature = "xwing")]
#[test]
fn xwing_scan_miss_path_allocates_nothing() {
    use sealring::{
        Kem,
        XWing,
        adapters::xwing::XWingSecretKey,
    };

    let aad = b"scan-alloc-xwing-aad";
    let mut rng = ChaCha20Rng::seed_from_u64(55);

    let recipient = Recipient::<XWing>::new(XWingSecretKey::generate(&mut rng));
    let stranger_pk = XWing::derive_pk(&XWingSecretKey::generate(&mut rng));

    let envelopes: Vec<_> = (0..200)
        .map(|i| {
            sealring::seal::<XWing, TestDomain>(
                &stranger_pk,
                &vec![(i % 256) as u8],
                aad,
                &mut rng,
            )
            .unwrap()
        })
        .collect();
    let refs: Vec<_> = envelopes.iter().collect();

    let mut scanner = Scanner::<XWing, TestDomain>::new(recipient);

    let (results, count) =
        count_allocations(|| scanner.scan(refs.iter().copied(), aad).collect::<Vec<_>>());

    assert!(results.is_empty());
    assert_eq!(count, 0, "xwing scan miss path must not allocate");
}
