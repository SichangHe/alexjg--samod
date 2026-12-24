//! What `actors/small_cases.rs` needs to know about the inside of a `DocumentActor`.
use super::*;

impl DocumentActor {
    /// Everything that later behaviour depends on, except: what is saved to disk, statistics, times and IDs (`conns` names the
    /// connections).
    pub(crate) fn digest(&self, conns: &[(ConnectionId, usize)]) -> String {
        let mut s = format!("{:?} {:?} ", self.run_state, self.doc.save());
        for (c, to) in conns {
            s += &format!("[{to}: ");
            if let Some(p) = self.peer_connections.get(c) {
                s += &format!(
                    "{:?} {} {:?} {:?} {} {} {:?} {}",
                    p.sync_state,
                    p.has_requested,
                    p.share_policy,
                    p.last_share_config,
                    p.state().last_sent.is_some(),
                    p.state().last_received.is_some(),
                    p.pending_sync_messages,
                    self.check_policy_tasks.values().any(|x| x == c),
                );
            }
            s += &match &self.phase {
                Phase::Loading(l) => format!(" loading {:?}", l.pending(*c)),
                Phase::Requesting(r) => format!(" requesting {:?}", r.peer(*c)),
                Phase::Ready(_) => " ready".to_string(),
            };
            s += "]";
        }
        s
    }

    /// The number of messages that wait for the storage or for the share policy.
    pub(crate) fn longest_wait(&self) -> usize {
        let policy = self.peer_connections.values().map(|p| p.pending_sync_messages.len());
        let load = match &self.phase {
            Phase::Loading(l) => l.pending_msg_count(),
            _ => 0,
        };
        policy.max().unwrap_or(0).max(load)
    }

    /// The reasons for which the timer may make no message for this connection.
    pub(crate) fn may_be_silent(&self, c: ConnectionId) -> bool {
        let p = &self.peer_connections[&c];
        let Some(config) = p.share_config() else {
            return true; // the policy has not answered yet
        };
        if !config.can_read() {
            return true; // the other side may not even know whether we have it
        }
        let heads = self.doc.get_heads();
        if p.sync_state.their_heads.as_ref() == Some(&heads) {
            return true; // the other side has said that it has exactly our changes (or, like us, none)
        }
        match &self.phase {
            Phase::Loading(_) => true,
            // - the holder is set not to speak first, and has heard nothing
            // - we take no changes, and the other side has all of ours
            Phase::Ready(_) => {
                !config.announce && !p.has_requested && p.sync_state.their_heads.is_none()
                    || !config.can_write() && p.sync_state.shared_heads == heads
            }
            // - the other side said that it does not have the document, or has asked for it itself
            // - we are just getting it from somebody else
            Phase::Requesting(r) => r.other_lacks_it(c) || !config.can_request() || r.others_send_it(c),
        }
    }
}
