#![cfg(feature = "tokio")]
//! Two connected peers lack a document and search for it one after the other. Both searches must end.
use futures::channel::mpsc::unbounded;
use samod::{DocumentId, Repo, ShareConfig};
use std::{
    sync::{Arc, Mutex},
    time::Duration,
};
mod tincans;

/// A document that neither peer has.
async fn missing_document() -> DocumentId {
    let other = Repo::build_tokio().load().await;
    let doc = other.create(automerge::Automerge::new()).await.unwrap();
    doc.document_id().clone()
}

#[tokio::test]
async fn both_searches_end() {
    let alice = Repo::build_tokio().load().await;
    let bob = Repo::build_tokio().load().await;
    let id = missing_document().await;
    let _connection = tincans::connect_repos(&alice, &bob).await;

    assert!(alice.find(id.clone()).await.unwrap().is_none());
    let bobs = tokio::time::timeout(Duration::from_secs(5), bob.find(id)).await;
    assert!(bobs.expect("Bob's search does not end").unwrap().is_none());
}

/// Bob's share policy lets him ask Alice only after she has asked him.
#[tokio::test]
async fn search_ends_after_a_policy_change() {
    let (policy_tx, policy_rx) = unbounded();
    let policy_rx = Arc::new(Mutex::new(Some(policy_rx)));
    let policy = move |_, _| policy_rx.lock().unwrap().take().unwrap();
    let alice = Repo::build_tokio().load().await;
    let bob = Repo::build_tokio().with_share_policy(policy).load().await;
    policy_tx
        .unbounded_send(ShareConfig::read_write().with_announce(false))
        .unwrap();
    let id = missing_document().await;
    let _connection = tincans::connect_repos(&alice, &bob).await;

    assert!(alice.find(id.clone()).await.unwrap().is_none());
    policy_tx.unbounded_send(ShareConfig::read_write()).unwrap();
    tokio::time::sleep(Duration::from_millis(200)).await;
    let bobs = tokio::time::timeout(Duration::from_secs(5), bob.find(id)).await;
    assert!(bobs.expect("Bob's search does not end").unwrap().is_none());
}
