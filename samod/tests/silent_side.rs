#![cfg(feature = "tokio")]
//! B has the document but does not announce it, so B stays silent until A asks.
//! What happens when A's first request is lost, with the sync timeout on?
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
