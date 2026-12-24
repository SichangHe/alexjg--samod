#![cfg(feature = "tokio")]
//! `small_cases.rs` in samod-core plays the clock itself. Here the clock of the runtime runs: does it reach the sync timeout of every
//! document, at the right times, on each runtime, and also while another document waits for its storage or its share policy?
mod netem;
use automerge::Automerge;
use futures::{FutureExt, StreamExt, stream};
use netem::{Action, Dir, Policy, connect};
use samod::storage::{InMemoryStorage, Storage, StorageKey};
use samod::{BackoffConfig, DocumentId, PeerId, Repo, ShareConfig, transport::channel::ChannelDialer};
use std::collections::HashMap;
use std::sync::{Arc, Mutex};
use std::time::Duration;
use tokio::time::Instant;

async fn new_id() -> DocumentId {
    Repo::build_tokio().load().await.create(Automerge::new()).await.unwrap().document_id().clone()
}

/// Every message is lost. When does A ask? (The clock of the runtime jumps to the next timer, so the times are exact.)
#[tokio::test(start_paused = true)]
async fn asks_again_after_each_timeout() {
    for (timeout, step) in [(100, 100), (101, 200), (250, 300), (1000, 1000)] {
        let a = Repo::build_tokio().with_sync_timeout(Duration::from_millis(timeout)).load().await;
        let b = Repo::build_tokio().load().await;
        let times = Arc::new(Mutex::new(Vec::new()));
        let t2 = times.clone();
        let policy: Policy = Box::new(move |d, _| {
            assert_eq!(d, Dir::AtoB, "B has heard nothing, so it must be silent");
            t2.lock().unwrap().push(Instant::now());
            Action::Drop
        });
        let _link = connect(&a, &b, policy).await;
        let search = tokio::spawn(a.find(new_id().await));
        tokio::time::sleep(Duration::from_millis(10 * step + 50)).await;
        let times = times.lock().unwrap().clone();
        // the first timeout may come early: it does not start with the search
        let gaps: Vec<_> = times.windows(2).skip(1).map(|w| (w[1] - w[0]).as_millis() as u64).collect();
        println!("timeout {timeout} ms: {} requests, {gaps:?} ms between them", times.len());
        assert!(times.len() >= 10 && gaps.iter().all(|g| g.abs_diff(step) <= 2), "{gaps:?}");
        search.abort();
    }
}

/// Storage that never answers for one document.
#[derive(Clone)]
struct Stuck(InMemoryStorage, DocumentId);
impl Storage for Stuck {
    async fn load(&self, key: StorageKey) -> Option<Vec<u8>> {
        self.0.load(key).await
    }
    async fn load_range(&self, prefix: StorageKey) -> HashMap<StorageKey, Vec<u8>> {
        if format!("{prefix}").contains(&self.1.to_string()) {
            std::future::pending::<()>().await;
        }
        self.0.load_range(prefix).await
    }
    async fn put(&self, key: StorageKey, data: Vec<u8>) {
        self.0.put(key, data).await
    }
    async fn delete(&self, key: StorageKey) {
        self.0.delete(key).await
    }
}

/// 50 documents, and two more whose storage or share policy never answers: each of the 50 is asked for again and again.
#[tokio::test(start_paused = true)]
async fn reaches_every_document_beside_stuck_ones() {
    let (no_disk, no_policy) = (new_id().await, new_id().await);
    let p = no_policy.clone();
    let a = Repo::build_tokio()
        .with_storage(Stuck(InMemoryStorage::new(), no_disk.clone()))
        .with_share_policy(move |d: DocumentId, _: PeerId| {
            if d == p { stream::pending().left_stream() } else { stream::iter([ShareConfig::read_write()]).right_stream() }
        })
        .with_sync_timeout(Duration::from_millis(100))
        .load()
        .await;
    let b = Repo::build_tokio().load().await;
    let sent = Arc::new(Mutex::new(0));
    let s2 = sent.clone();
    let policy: Policy = Box::new(move |_, _| {
        *s2.lock().unwrap() += 1;
        Action::Drop
    });
    let _link = connect(&a, &b, policy).await;
    let mut searches = vec![tokio::spawn(a.find(no_disk)), tokio::spawn(a.find(no_policy))];
    for _ in 0..50 {
        searches.push(tokio::spawn(a.find(new_id().await)));
    }
    tokio::time::sleep(Duration::from_millis(150)).await;
    for _ in 0..5 {
        let before = *sent.lock().unwrap();
        tokio::time::sleep(Duration::from_millis(1000)).await;
        // 10 timeouts for each of the 50 documents
        assert_eq!(*sent.lock().unwrap() - before, 500);
    }
    searches.iter().for_each(|s| s.abort());
}

/// Nobody has the document; Alice's search ends, and then Bob's ends only because of the timeout (see `silent_side.rs`).
async fn bobs_search_ends(alice: Repo, bob: Repo, id: DocumentId) -> bool {
    let acceptor = bob.make_acceptor(url::Url::parse("ws://clock:0").unwrap()).unwrap();
    let dialer = alice.dial(BackoffConfig::default(), Arc::new(ChannelDialer::new(acceptor))).unwrap();
    dialer.established().await.unwrap();
    assert!(alice.find(id.clone()).await.unwrap().is_none());
    futures::select! {
        r = bob.find(id).fuse() => r.unwrap().is_none(),
        _ = futures_timer::Delay::new(Duration::from_secs(3)).fuse() => false,
    }
}

const T: Duration = Duration::from_millis(100);

#[tokio::test]
async fn real_time_on_tokio() {
    let new = async || Repo::build_tokio().with_sync_timeout(T).load().await;
    assert!(bobs_search_ends(new().await, new().await, new_id().await).await);
}

#[cfg(feature = "threadpool")]
#[tokio::test]
async fn real_time_with_a_threadpool() {
    let new = async || {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(2).build().unwrap();
        Repo::build_tokio().with_concurrency(samod::ConcurrencyConfig::Threadpool(pool)).with_sync_timeout(T).load().await
    };
    assert!(bobs_search_ends(new().await, new().await, new_id().await).await);
}

#[test]
fn real_time_on_a_local_pool() {
    let id = tokio::runtime::Builder::new_current_thread().enable_all().build().unwrap().block_on(new_id());
    let mut pool = futures::executor::LocalPool::new();
    let spawner = pool.spawner();
    let ends = pool.run_until(async move {
        let new = async || Repo::build_localpool(spawner.clone()).with_sync_timeout(T).load_local().await;
        bobs_search_ends(new().await, new().await, id).await
    });
    assert!(ends);
}
