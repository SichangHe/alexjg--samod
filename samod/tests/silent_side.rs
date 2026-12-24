#![cfg(feature = "tokio")]
//! B has the document but does not announce it, so B stays silent until A asks.
//! What happens when A's first request is lost, with the sync timeout on? And does a search end when nobody has the document?
mod netem;
use automerge::Automerge;
use netem::*;
use samod::{Repo, ShareConfig};
use std::time::Duration;

/// (A found the document, link log)
async fn run(announce: bool, lose_first: bool) -> (bool, Vec<String>) {
    let t = Duration::from_millis(100);
    let a = Repo::build_tokio().with_sync_timeout(t).load().await;
    let b = Repo::build_tokio()
        .with_sync_timeout(t)
        .with_share_policy(ShareConfig::read_write().with_announce(announce))
        .load()
        .await;
    let hb = b.create(Automerge::new()).await.unwrap();
    put(&hb, "x", 1);
    let policy: Policy = Box::new(move |d, i| {
        if lose_first && d == Dir::AtoB && i == 0 { Action::Drop } else { Action::Deliver }
    });
    let (_dh, ctl) = connect(&a, &b, policy).await;
    let found = tokio::time::timeout(Duration::from_secs(5), a.find(hb.document_id().clone())).await;
    let ok = matches!(found, Ok(Ok(Some(_))));
    let log = ctl.log.lock().unwrap().clone();
    (ok, log)
}

/// Without the resend in `Request::on_sync_timeout`, A sent one frame and both
/// sides stayed silent for good, even with the sync timeout.
#[tokio::test]
async fn lost_first_request_to_a_silent_side_is_repeated() {
    for (announce, lose) in [(false, false), (true, true), (false, true)] {
        let (ok, log) = run(announce, lose).await;
        println!("announce={announce} first request lost={lose}: found={ok}, {} frames\n{}", log.len(), log[..log.len().min(6)].join("\n"));
        assert!(ok, "announce={announce} lost={lose}");
    }
}

/// Nobody has the document. (a) B's answer "I do not have it" is lost. (b) A has asked B, and then B's user asks as well.
/// Returns whether each search ended.
async fn nobody(timeout: Option<Duration>, lose_answer: bool) -> (bool, bool) {
    let repo = || async move {
        let r = Repo::build_tokio();
        if let Some(t) = timeout { r.with_sync_timeout(t).load().await } else { r.load().await }
    };
    let (a, b) = (repo().await, repo().await);
    // an ID that nobody has
    let id = Repo::build_tokio().load().await.create(Automerge::new()).await.unwrap().document_id().clone();
    let policy: Policy = Box::new(move |d, i| {
        if lose_answer && d == Dir::BtoA && i == 0 { Action::Drop } else { Action::Deliver }
    });
    let (_dh, _ctl) = connect(&a, &b, policy).await;
    let wait = Duration::from_secs(3);
    let ends = async |r: &Repo| matches!(tokio::time::timeout(wait, r.find(id.clone())).await, Ok(Ok(None)));
    let a_ends = ends(&a).await;
    (a_ends, ends(&b).await)
}

#[tokio::test]
async fn search_ends_when_nobody_has_the_document() {
    let t = Some(Duration::from_millis(100));
    let (lost, both, old) = tokio::join!(nobody(t, true), nobody(t, false), nobody(None, false));
    println!("timeout, answer lost: {lost:?}; timeout: {both:?}; no timeout: {old:?}");
    assert_eq!((lost, both), ((true, true), (true, true)));
    // without the timeout B's search does not end, although nothing is lost
    assert_eq!(old, (true, false));
}
