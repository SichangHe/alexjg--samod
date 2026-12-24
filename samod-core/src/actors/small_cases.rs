//! Every order of events, for small cases, on the real code.
//!
//! Two (or three) computers are run from the real `Hub` and the real `DocumentActor`s. Each has one document at most (two in the cases i). The program
//! visits every state that they can get into by these events, in any order and any number:
//!   - the first message of a link arrives, or it is lost;
//!   - the sync timer of one computer fires (a hub tick, with a timeout of one tick);
//!   - and once each: somebody asks for the document, the storage answers, the share policy answers, somebody edits, a sharing
//!     rule changes, the connection breaks and comes back. It can also break on one side: that side notices and connects again,
//!     and the other side keeps the dead connection until it notices too.
//! There is one limit, `cap`: a link that has so many messages loses the next one, and an event is left out if more messages would
//! have to wait for the storage or for the share policy.
//!
//! States are compared by `Node::digest`, which has everything that later behaviour depends on. The visited states form a graph.
//! A run that never ends stays at last in one strongly connected part of the graph. `bad_part` looks for a part in which the goal
//! is not reached although the timers keep firing and enough messages arrive (`Fair`).
use std::collections::{BTreeMap, HashMap, VecDeque};
use std::hash::{DefaultHasher, Hash, Hasher};
use std::sync::Mutex;
use std::time::Duration;

use automerge::{ActorId, Automerge, ROOT, transaction::CommitOptions, transaction::Transactable};
use rand::SeedableRng;

use super::document::io::{DocumentIoResult, DocumentIoTask};
use super::document::{DocActorResult, DocumentActor};
use super::hub::io::HubIoAction;
use super::hub::{DispatchedCommand, Hub, HubEvent};
use crate::io::{IoResult, IoTaskId, StorageResult, StorageTask};
use crate::network::{BackoffConfig, DialerConfig, ListenerConfig};
use crate::{
    CommandResult, ConnectionId, DocSearchPhase, DocumentActorId, DocumentId, PeerId, ShareConfig, StorageKey,
    UnixTimestamp,
};

static T0: std::sync::LazyLock<UnixTimestamp> = std::sync::LazyLock::new(|| UnixTimestamp::from_millis(1_000_000));

/// A dead connection to computer `a` leads to `a + OLD`.
const OLD: usize = 100;

fn doc_id(d: usize) -> DocumentId {
    DocumentId::new(&mut rand::rngs::StdRng::seed_from_u64(7 + d as u64))
}

/// `n` changes in a row by author `who`, on top of `doc`.
fn edit(doc: &mut Automerge, who: u8, n: i64) {
    doc.set_actor(ActorId::from([who]));
    for i in 0..n {
        let mut tx = doc.transaction();
        tx.put(ROOT, format!("k{who}"), i).unwrap();
        tx.commit_with(CommitOptions::default().with_time(0));
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Ev {
    Deliver(usize, usize),
    Lose(usize, usize),
    Timer(usize),
    Find(usize),
    /// ask for the second document
    Find2(usize),
    Load(usize),
    Policy(usize),
    Edit(usize),
    /// the `k`-th change of a sharing rule
    Share(usize),
    Reconnect,
    /// this side of link 0 loses the connection; the other side does not know
    Break(usize),
    /// link 0 is connected again (the other side may still have the dead connection)
    Redial,
    /// this side of link 0 finds out that the old connection is dead
    Notice(usize),
}

/// One case: what each computer has and does.
#[derive(Clone, Debug)]
struct Case {
    name: &'static str,
    /// changes in the storage of each computer: (author, number)
    has: Vec<Vec<(u8, i64)>>,
    /// a second document: who has it, and who asks for it
    second: Option<(Vec<Vec<(u8, i64)>>, Vec<usize>)>,
    share: Vec<ShareConfig>,
    /// changes of the sharing rules: (computer, its new rule for all others), at any time, in this order for each computer
    change: Vec<(usize, ShareConfig)>,
    links: Vec<(usize, usize)>,
    /// computers on which somebody asks for the document, at any time
    find: Vec<usize>,
    /// storage (or policy) answers at any time instead of at once
    slow: bool,
    edit: Vec<usize>,
    reconnect: bool,
    /// a side of link 0 that loses the connection alone
    breaks: Option<usize>,
    timers: bool,
    fair: Fair,
    cap: usize,
}

impl Case {
    fn has(&self, d: usize) -> &Vec<Vec<(u8, i64)>> {
        if d == 0 { &self.has } else { &self.second.as_ref().unwrap().0 }
    }

    fn docs(&self) -> usize {
        1 + self.second.is_some() as usize
    }
}

struct Node {
    hub: Hub,
    actors: BTreeMap<u32, (DocumentActorId, DocumentActor)>,
    storage: HashMap<StorageKey, Vec<u8>>,
    share: ShareConfig,
    conns: Vec<(ConnectionId, usize)>,
    held_load: Vec<(DocumentActorId, IoTaskId, StorageTask)>,
    held_policy: Vec<(DocumentActorId, IoTaskId)>,
    slow: bool,
    timeouts_seen: usize,
    docs: usize,
    /// for each document: whether the user has asked, and what `Repo::find` has answered. (Only filled if EARLY is set.)
    find: Vec<(bool, Option<bool>)>,
}

impl Node {
    fn new(i: usize, case: &Case) -> Self {
        let mut rng = rand::rngs::StdRng::seed_from_u64(i as u64);
        let mut loader = Hub::load(PeerId::from(format!("n{i}").as_str()));
        let mut hub = loop {
            match loader.step(&mut rng, *T0) {
                crate::LoaderState::NeedIo(tasks) => {
                    for t in tasks {
                        let payload = match t.action {
                            StorageTask::Load { .. } => StorageResult::Load { value: Some(format!("s{i}").into_bytes()) },
                            _ => StorageResult::Put,
                        };
                        loader.provide_io_result(IoResult { task_id: t.task_id, payload });
                    }
                }
                crate::LoaderState::Loaded(hub) => break *hub,
            }
        };
        if case.timers {
            hub.set_sync_timeout_ticks(Some(1));
        }
        let mut storage = HashMap::new();
        for d in 0..case.docs() {
            let mut doc = Automerge::new();
            for &(who, n) in &case.has(d)[i] {
                edit(&mut doc, who, n);
            }
            if !case.has(d)[i].is_empty() {
                let key = StorageKey::snapshot_prefix(&doc_id(d)).with_component("x".into()).unwrap();
                storage.insert(key, doc.save());
            }
        }
        Node {
            hub,
            actors: BTreeMap::new(),
            storage,
            share: case.share[i],
            conns: Vec::new(),
            held_load: Vec::new(),
            held_policy: Vec::new(),
            slow: case.slow,
            timeouts_seen: 0,
            docs: case.docs(),
            find: vec![(false, None); case.docs()],
        }
    }

    /// Run one hub event and everything that it causes on this computer. Returns the messages for the network, and command results.
    fn hub_event(&mut self, ev: HubEvent, net: &mut Vec<(ConnectionId, Vec<u8>)>) -> Vec<CommandResult> {
        let mut rng = rand::rngs::StdRng::seed_from_u64(1);
        let mut todo = VecDeque::from([ev]);
        let (mut done, mut told) = (Vec::new(), std::collections::HashSet::new());
        while let Some(ev) = todo.pop_front() {
            let r = self.hub.handle_event(&mut rng, *T0, ev);
            done.extend(r.completed_commands.into_values());
            for t in r.new_tasks {
                if let HubIoAction::Send { connection_id, msg } = t.action {
                    net.push((connection_id, msg));
                }
            }
            for args in r.spawn_actors {
                let id = args.actor_id();
                let (actor, out) = DocumentActor::new(*T0, args);
                self.actors.insert(u32::from(id), (id, actor));
                self.doc_result(id, out, &mut todo);
            }
            // the hub tells its documents in any order; here the first document is always the first
            let mut messages = r.actor_messages;
            if self.docs > 1 {
                messages.sort_by_key(|(id, _)| self.actors[&u32::from(*id)].1.document_id() != &doc_id(0));
            }
            for (id, msg) in messages {
                if matches!(msg.0, super::messages::HubToDocMsgPayload::SyncTimeout) {
                    self.timeouts_seen += 1;
                    assert!(told.insert(u32::from(id)), "one document was told twice");
                }
                let out = self.actors.get_mut(&u32::from(id)).unwrap().1.handle_message(*T0, msg).unwrap();
                self.doc_result(id, out, &mut todo);
            }
            for d in 0..self.docs {
                // what `Repo::find` does with each new state of the search
                if self.find[d] == (true, None) && (self.ready(d) || self.told_unavailable(d)) {
                    self.find[d].1 = Some(self.ready(d));
                }
            }
        }
        done
    }

    fn doc_result(&mut self, id: DocumentActorId, out: DocActorResult, todo: &mut VecDeque<HubEvent>) {
        todo.extend(out.outgoing_messages.into_iter().map(|m| HubEvent::actor_message(id, m)));
        for t in out.io_tasks {
            match t.action {
                DocumentIoTask::Storage(s @ StorageTask::LoadRange { .. }) if self.slow => {
                    self.held_load.push((id, t.task_id, s))
                }
                DocumentIoTask::CheckSharePolicy { .. } if self.slow => self.held_policy.push((id, t.task_id)),
                DocumentIoTask::Storage(s) => self.storage_task(id, t.task_id, s, todo),
                DocumentIoTask::CheckSharePolicy { .. } => self.policy(id, t.task_id, todo),
            }
        }
    }

    fn io(&mut self, id: DocumentActorId, task_id: IoTaskId, payload: DocumentIoResult, todo: &mut VecDeque<HubEvent>) {
        let out = self.actors.get_mut(&u32::from(id)).unwrap().1.handle_io_complete(*T0, IoResult { task_id, payload }).unwrap();
        self.doc_result(id, out, todo);
    }

    fn policy(&mut self, id: DocumentActorId, task: IoTaskId, todo: &mut VecDeque<HubEvent>) {
        self.io(id, task, DocumentIoResult::CheckSharePolicy(self.share), todo);
    }

    fn storage_task(&mut self, id: DocumentActorId, task: IoTaskId, s: StorageTask, todo: &mut VecDeque<HubEvent>) {
        let r = match s {
            StorageTask::Load { key } => StorageResult::Load { value: self.storage.get(&key).cloned() },
            StorageTask::LoadRange { prefix } => StorageResult::LoadRange {
                values: self.storage.iter().filter(|(k, _)| prefix.is_prefix_of(k)).map(|(k, v)| (k.clone(), v.clone())).collect(),
            },
            // what is saved is never read again here
            StorageTask::Put { .. } => StorageResult::Put,
            StorageTask::Delete { .. } => StorageResult::Delete,
        };
        self.io(id, task, DocumentIoResult::Storage(r), todo);
    }

    fn finish(&mut self, mut todo: VecDeque<HubEvent>, net: &mut Vec<(ConnectionId, Vec<u8>)>) {
        while let Some(e) = todo.pop_front() {
            self.hub_event(e, net);
        }
    }

    fn actor(&self, d: usize) -> Option<&DocumentActor> {
        assert!(self.actors.len() <= self.docs);
        self.actors.values().map(|a| &a.1).find(|a| self.docs == 1 || a.document_id() == &doc_id(d))
    }

    fn ready(&self, d: usize) -> bool {
        self.actor(d).is_some_and(|a| a.is_document_ready())
    }

    /// The user is told that nobody has the document.
    fn told_unavailable(&self, d: usize) -> bool {
        self.hub.search_phase(&doc_id(d)).is_some_and(|phase| {
            matches!(&phase, DocSearchPhase::Searching(_))
                && crate::DocSearch { phase, pending_connections: Vec::new() }.is_currently_unavailable()
        })
    }

    fn digest(&self) -> String {
        let mut s = format!("{} {} {:?} {:?} ", self.held_load.len(), self.held_policy.len(), self.share, self.find);
        for d in 0..self.docs {
            if let Some(a) = self.actor(d) {
                s += &a.digest(&self.conns);
                s += &format!("{:?}", self.told_unavailable(d));
            }
            s += "; ";
        }
        s
    }
}

struct World {
    case: Case,
    nodes: Vec<Node>,
    /// (from, to) -> messages; the flag: made by the sender's timer
    net: BTreeMap<(usize, usize), VecDeque<(Vec<u8>, bool)>>,
    once: Vec<Ev>,
    /// messages made in the last step, also those that a full link lost, as `bit`s
    made: u64,
}

impl World {
    fn new(case: &Case) -> Self {
        let mut w = World {
            nodes: (0..case.has.len()).map(|i| Node::new(i, case)).collect(),
            net: BTreeMap::new(),
            made: 0,
            once: case.find.iter().map(|i| Ev::Find(*i)).chain(case.edit.iter().map(|i| Ev::Edit(*i))).collect(),
            case: case.clone(),
        };
        if case.reconnect {
            w.once.push(Ev::Reconnect);
        }
        w.once.extend(case.breaks.map(Ev::Break));
        w.once.extend((0..case.change.len()).map(Ev::Share));
        w.once.extend(case.second.iter().flat_map(|s| &s.1).map(|i| Ev::Find2(*i)));
        w.connect(case.links.len());
        w
    }

    /// Make the first `n` links, with a handshake that loses nothing.
    fn connect(&mut self, n: usize) {
        let url = |s: &str| url::Url::parse(s).unwrap();
        for (a, b) in self.case.links[..n].to_vec() {
            self.net.insert((a, b), VecDeque::new());
            self.net.insert((b, a), VecDeque::new());
            let backoff = BackoffConfig { initial_delay: Duration::from_secs(9), max_delay: Duration::from_secs(9), max_retries: None };
            let ev = HubEvent::add_dialer(DialerConfig { url: url("test://d"), backoff });
            let CommandResult::AddDialer { dialer_id } = self.command(a, ev) else { panic!() };
            let ev = HubEvent::add_listener(ListenerConfig { url: url("test://l") });
            let CommandResult::AddListener { listener_id } = self.command(b, ev) else { panic!() };
            for (i, other, ev) in [
                (b, a, HubEvent::create_listener_connection(listener_id, None)),
                (a, b, HubEvent::create_dialer_connection(dialer_id, None)),
            ] {
                let mut net = Vec::new();
                let r = self.nodes[i].hub_event(ev.event, &mut net);
                let Some(CommandResult::CreateConnection { connection_id }) = r.into_iter().next() else { panic!() };
                self.nodes[i].conns.push((connection_id, other));
                self.send(i, net, false);
            }
            // join and its answer
            self.deliver(a, b);
            self.deliver(b, a);
        }
    }

    fn command(&mut self, i: usize, c: DispatchedCommand) -> CommandResult {
        let mut net = Vec::new();
        let r = self.nodes[i].hub_event(c.event, &mut net).pop().unwrap();
        self.send(i, net, false);
        r
    }

    fn send(&mut self, i: usize, net: Vec<(ConnectionId, Vec<u8>)>, timer: bool) {
        for (c, m) in net {
            // (what is sent on a dead connection is lost)
            if let Some((_, to)) = self.nodes[i].conns.iter().find(|x| x.0 == c)
                && let Some(q) = self.net.get_mut(&(i, *to))
            {
                q.push_back((m, timer));
            }
        }
    }

    fn deliver(&mut self, a: usize, b: usize) {
        let (m, _) = self.net.get_mut(&(a, b)).unwrap().pop_front().unwrap();
        let c = self.nodes[b].conns.iter().find(|x| x.1 == a).unwrap().0;
        self.command(b, HubEvent::receive(c, m));
    }

    fn events(&self) -> Vec<Ev> {
        let mut v = Vec::new();
        for (&(a, b), q) in &self.net {
            if !q.is_empty() {
                v.push(Ev::Deliver(a, b));
                if self.case.timers {
                    v.push(Ev::Lose(a, b));
                }
            }
        }
        for (i, n) in self.nodes.iter().enumerate() {
            if self.case.timers {
                v.push(Ev::Timer(i));
            }
            if !n.held_load.is_empty() {
                v.push(Ev::Load(i));
            }
            if !n.held_policy.is_empty() {
                v.push(Ev::Policy(i));
            }
        }
        for e in &self.once {
            let too_soon = match e {
                Ev::Edit(i) => !self.nodes[*i].ready(0),
                Ev::Share(k) => {
                    let who = |j: usize| self.case.change[j].0;
                    self.once.iter().any(|f| matches!(f, Ev::Share(j) if j < k && who(*j) == who(*k)))
                }
                _ => false,
            };
            if !too_soon {
                v.push(*e);
            }
        }
        v
    }

    fn apply(&mut self, e: Ev) {
        let taken = |l| matches!(e, Ev::Deliver(a, b) | Ev::Lose(a, b) if (a, b) == l) as usize;
        let before: Vec<_> = self.net.iter().map(|(l, q)| (*l, q.len() - taken(*l))).collect();
        self.step(e);
        self.made = 0;
        for (l, n) in before {
            let Some(q) = self.net.get_mut(&l) else { continue };
            if !matches!(e, Ev::Reconnect | Ev::Break(_) | Ev::Redial | Ev::Notice(_)) {
                self.made |= q.iter().skip(n).map(|m| bit(&self.case, l, m)).fold(0, |x, y| x | y);
            }
            if self.case.timers {
                q.truncate(self.case.cap); // a full link loses what comes next
            }
        }
    }

    fn step(&mut self, e: Ev) {
        self.once.retain(|x| *x != e);
        match e {
            Ev::Deliver(a, b) => self.deliver(a, b),
            Ev::Lose(a, b) => {
                self.net.get_mut(&(a, b)).unwrap().pop_front().unwrap();
            }
            Ev::Timer(i) => {
                let mut net = Vec::new();
                let seen = self.nodes[i].timeouts_seen;
                self.nodes[i].hub_event(HubEvent::tick(), &mut net);
                let n = &self.nodes[i];
                assert_eq!(n.timeouts_seen, seen + n.actors.len(), "a document was not told about the timeout");
                // a message to every neighbour, except for the reasons that `may_be_silent` allows
                for (c, _) in &n.conns {
                    for d in 0..n.docs {
                        let name = doc_id(d).to_string();
                        let about = |m: &[u8]| n.docs == 1 || m.windows(name.len()).any(|w| w == name.as_bytes());
                        if !net.iter().any(|(x, m)| x == c && about(m))
                            && let Some(a) = n.actor(d)
                        {
                            assert!(std::env::var("SILENT").is_ok() || a.may_be_silent(*c), "timer of {i} made no message:\n{}", n.digest());
                        }
                    }
                }
                self.send(i, net, true);
            }
            Ev::Find(i) | Ev::Find2(i) => {
                let d = matches!(e, Ev::Find2(_)) as usize;
                self.nodes[i].find[d].0 = std::env::var("EARLY").is_ok();
                self.command(i, HubEvent::search_for_doc(doc_id(d)));
            }
            Ev::Load(i) | Ev::Policy(i) => {
                let mut net = Vec::new();
                let mut todo = VecDeque::new();
                let n = &mut self.nodes[i];
                if matches!(e, Ev::Load(_)) {
                    for (a, t, s) in std::mem::take(&mut n.held_load) {
                        n.storage_task(a, t, s, &mut todo);
                    }
                } else {
                    for (a, t) in std::mem::take(&mut n.held_policy) {
                        n.policy(a, t, &mut todo);
                    }
                }
                n.finish(todo, &mut net);
                self.send(i, net, false);
            }
            Ev::Edit(i) => {
                let n = &mut self.nodes[i];
                let (id, a) = n.actors.values_mut().find(|a| a.1.document_id() == &doc_id(0)).unwrap();
                let id = *id;
                let out = a.with_document(*T0, |d| edit(d, 10 + i as u8, 1)).unwrap().actor_result;
                let (mut net, mut todo) = (Vec::new(), VecDeque::new());
                n.doc_result(id, out, &mut todo);
                n.finish(todo, &mut net);
                self.send(i, net, false);
            }
            Ev::Share(k) => {
                let (i, config) = self.case.change[k];
                let n = &mut self.nodes[i];
                n.share = config;
                let (mut net, mut todo) = (Vec::new(), VecDeque::new());
                // each document hears it for each other computer (see `share_policy.rs` in samod)
                let mut others: Vec<_> = n.conns.iter().map(|c| c.1 % OLD).collect();
                others.sort();
                others.dedup();
                for id in n.actors.values().map(|a| a.0).collect::<Vec<_>>() {
                    for o in &others {
                        let msg = super::messages::HubToDocMsg::update_share_policy(PeerId::from(format!("n{o}").as_str()), config);
                        let out = n.actors.get_mut(&u32::from(id)).unwrap().1.handle_message(*T0, msg).unwrap();
                        n.doc_result(id, out, &mut todo);
                    }
                }
                n.finish(todo, &mut net);
                self.send(i, net, false);
            }
            Ev::Break(i) => {
                let (a, b) = self.case.links[0];
                let other = a + b - i;
                let k = self.nodes[i].conns.iter().position(|x| x.1 == other).unwrap();
                let c = self.nodes[i].conns.remove(k).0;
                self.nodes[other].conns.iter_mut().find(|x| x.1 == i).unwrap().1 = i + OLD;
                // what this side has sent may still arrive; what the other side has sent is lost
                self.net.remove(&(other, i));
                let q = self.net.remove(&(i, other)).unwrap();
                self.net.insert((i + OLD, other), q);
                self.lost(i, c);
                self.once.extend([Ev::Redial, Ev::Notice(other)]);
            }
            Ev::Redial => self.connect(1),
            Ev::Notice(i) => {
                let k = self.nodes[i].conns.iter().position(|x| x.1 >= OLD).unwrap();
                let (c, old) = self.nodes[i].conns.remove(k);
                self.net.remove(&(old, i));
                self.lost(i, c);
            }
            Ev::Reconnect => {
                for n in &mut self.nodes {
                    // a policy question about the old connection is answered too late to matter
                    n.held_policy.clear();
                    for (c, _) in std::mem::take(&mut n.conns) {
                        n.hub_event(HubEvent::connection_lost(c), &mut Vec::new());
                    }
                }
                self.net.clear();
                self.connect(self.case.links.len());
            }
        }
    }

    /// Computer `i` finds out that its connection `c` is dead.
    fn lost(&mut self, i: usize, c: ConnectionId) {
        let mut net = Vec::new();
        self.nodes[i].hub_event(HubEvent::connection_lost(c), &mut net);
        self.send(i, net, false);
    }

    fn too_long(&self) -> bool {
        self.net.values().any(|q| q.len() > self.case.cap)
            || self.nodes.iter().any(|n| (0..n.docs).any(|d| n.actor(d).is_some_and(|a| a.longest_wait() > self.case.cap)))
    }

    fn digest(&self) -> u128 {
        let s = (self.nodes.iter().map(|n| n.digest()).collect::<Vec<_>>(), &self.net, &self.once);
        let h = |salt: u8| {
            let mut h = DefaultHasher::new();
            (salt, &s).hash(&mut h);
            h.finish()
        };
        (h(0) as u128) << 64 | h(1) as u128
    }

    /// Everybody who asked, and everybody who has an open copy, has all changes that the sharing rules let through to them (as the
    /// rules are now, and from computer to computer); and everybody who asked, but whom no copy can reach, is told so (or got a
    /// copy before the rules changed).
    fn goal(&self) -> bool {
        !self.once.iter().any(|e| matches!(e, Ev::Find(_) | Ev::Find2(_))) && (0..self.case.docs()).all(|d| self.goal_of(d))
    }

    fn goal_of(&self, d: usize) -> bool {
        let empty = Vec::new();
        let asked = if d == 0 { &self.case.find } else { self.case.second.as_ref().map_or(&empty, |s| &s.1) };
        let n = self.nodes.len();
        let mut need: Vec<Automerge> = (0..n)
            .map(|i| match self.nodes[i].actor(d) {
                Some(a) => a.document().clone(),
                None => Automerge::new(),
            })
            .collect();
        // whether the document can reach a computer: it is on a disk there, or an open copy has it
        let mut have: Vec<bool> = (0..n).map(|i| !self.case.has(d)[i].is_empty() || self.nodes[i].ready(d)).collect();
        for _ in 0..n {
            for &(a, b) in &self.case.links {
                for (from, to) in [(a, b), (b, a)] {
                    if have[from] && self.nodes[from].share.can_read() && self.nodes[to].share.can_write() {
                        have[to] = true;
                        let mut other = need[from].clone();
                        need[to].merge(&mut other).unwrap();
                    }
                }
            }
        }
        (0..n).all(|i| {
            let node = &self.nodes[i];
            let same = |a: &DocumentActor| {
                let (mut x, mut y) = (a.document().get_heads(), need[i].get_heads());
                x.sort();
                y.sort();
                !x.is_empty() && x == y
            };
            if have[i] {
                node.actor(d).is_none() && !asked.contains(&i) || node.ready(d) && node.actor(d).is_some_and(same)
            } else {
                !asked.contains(&i) || node.told_unavailable(d)
            }
        })
    }
}

/// Which messages arrive again and again if they are sent again and again. All others may be lost, always.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Fair {
    /// of the messages that a timer made for a link, some
    Timers,
    /// of each kind of message on each link (request, sync, "I do not have it"), some
    EachKind,
}

/// One bit for each document, link, kind of message, and whether a timer made it.
fn bit(case: &Case, link: (usize, usize), msg: &(Vec<u8>, bool)) -> u64 {
    let link = (link.0 % OLD, link.1);
    let k = case.links.iter().position(|l| *l == link).map(|k| 2 * k);
    let k = k.unwrap_or_else(|| 2 * case.links.iter().position(|l| (l.1, l.0) == link).unwrap() + 1);
    let has = |t: &[u8]| msg.0.windows(t.len()).any(|w| w == t);
    let kind = if has(b"doc-unavailable") {
        2
    } else if has(b"request") {
        1
    } else {
        assert!(has(b"sync"));
        0
    };
    let d = case.docs() > 1 && has(doc_id(1).to_string().as_bytes());
    1 << (6 * (k + 2 * case.links.len() * d as usize) + 2 * kind + msg.1 as usize)
}

/// The sets of messages of which some must arrive.
fn classes(case: &Case, fair: Fair) -> Vec<u64> {
    (0..2 * case.links.len() * case.docs())
        .flat_map(|k| match fair {
            Fair::Timers => vec![0b101010 << (6 * k)],
            Fair::EachKind => vec![0b11 << (6 * k), 0b1100 << (6 * k), 0b110000 << (6 * k)],
        })
        .collect()
}

#[derive(Clone, Copy)]
struct Edge {
    to: u32,
    ev: Ev,
    /// messages made in this step, and the message that arrives in it, as `bit`s
    made: u64,
    got: u64,
}

struct Graph {
    edges: Vec<Vec<Edge>>,
    goal: Vec<bool>,
    waiting: Vec<bool>,
    parent: Vec<(u32, Option<Ev>)>,
    left_out: usize,
}

impl Graph {
    fn path(&self, mut i: u32) -> Vec<Ev> {
        let mut p = Vec::new();
        while let (j, Some(e)) = self.parent[i as usize] {
            p.push(e);
            i = j;
        }
        p.reverse();
        p
    }
}

fn replay(case: &Case, path: &[Ev]) -> World {
    let mut w = World::new(case);
    for e in path {
        w.apply(*e);
    }
    w
}

type Next = (Ev, u64, u64, u128, bool, bool);

fn explore(case: &Case, limit: usize) -> Graph {
    let threads: usize = std::env::var("SMALL_CASES_THREADS").ok().and_then(|s| s.parse().ok()).unwrap_or(2);
    let w0 = World::new(case);
    let mut g = Graph { edges: vec![vec![]], goal: vec![w0.goal()], waiting: vec![true], parent: vec![(0, None)], left_out: 0 };
    let mut ids = HashMap::from([(w0.digest(), 0u32)]);
    let mut level = vec![0u32];
    while !level.is_empty() {
        // expand all states of this level, each by replaying its events from the start
        let next = Mutex::new((0usize, vec![None::<(Vec<Next>, usize)>; level.len()]));
        std::thread::scope(|s| {
            for _ in 0..threads {
                s.spawn(|| loop {
                    let k = {
                        let mut n = next.lock().unwrap();
                        if n.0 >= level.len() {
                            break;
                        }
                        n.0 += 1;
                        n.0 - 1
                    };
                    let path = g.path(level[k]);
                    let mut out = (Vec::new(), 0);
                    let mut first = Some(replay(case, &path));
                    for e in first.as_ref().unwrap().events() {
                        let mut w = first.take().unwrap_or_else(|| replay(case, &path));
                        let got = match e {
                            Ev::Deliver(a, b) => bit(case, (a, b), &w.net[&(a, b)][0]),
                            _ => 0,
                        };
                        w.apply(e);
                        if w.too_long() {
                            out.1 += 1;
                            continue;
                        }
                        let waiting = w.nodes.iter().any(|n| !n.held_load.is_empty() || !n.held_policy.is_empty())
                            || w.once.iter().any(|e| matches!(e, Ev::Find(_) | Ev::Find2(_) | Ev::Redial | Ev::Notice(_)));
                        out.0.push((e, w.made, got, w.digest(), w.goal(), waiting));
                    }
                    next.lock().unwrap().1[k] = Some(out);
                });
            }
        });
        let results = next.into_inner().unwrap().1;
        let mut new = Vec::new();
        for (from, (nexts, left_out)) in level.iter().zip(results.into_iter().flatten()) {
            g.left_out += left_out;
            for (ev, made, got, d, goal, waiting) in nexts {
                let to = *ids.entry(d).or_insert_with(|| {
                    g.edges.push(vec![]);
                    g.goal.push(goal);
                    g.waiting.push(waiting);
                    g.parent.push((*from, Some(ev)));
                    new.push(g.edges.len() as u32 - 1);
                    g.edges.len() as u32 - 1
                });
                g.edges[*from as usize].push(Edge { to, ev, made, got });
            }
        }
        assert!(g.edges.len() <= limit, "{}: more than {limit} states", case.name);
        level = new;
    }
    g
}

/// Strongly connected parts of the states `nodes`, over the edges that `keep` allows (Tarjan, without recursion).
fn parts(g: &Graph, nodes: &[u32], keep: &dyn Fn(u32, &Edge) -> bool) -> Vec<Vec<u32>> {
    let mut inside: HashMap<u32, (u32, u32, bool)> = HashMap::new(); // index, low, on stack
    let allowed: std::collections::HashSet<u32> = nodes.iter().copied().collect();
    let (mut stack, mut out, mut count) = (Vec::new(), Vec::new(), 0);
    for &root in nodes {
        if inside.contains_key(&root) {
            continue;
        }
        let mut calls = vec![(root, 0usize)];
        while let Some((v, k)) = calls.pop() {
            if k == 0 {
                inside.insert(v, (count, count, true));
                count += 1;
                stack.push(v);
            } else {
                let child = g.edges[v as usize][k - 1].to;
                if let (Some(c), Some(p)) = (inside.get(&child).copied(), inside.get_mut(&v))
                    && c.2
                    && keep(v, &g.edges[v as usize][k - 1])
                {
                    p.1 = p.1.min(c.1);
                }
            }
            if let Some(e) = g.edges[v as usize].get(k) {
                calls.push((v, k + 1));
                if allowed.contains(&e.to) && keep(v, e) && !inside.contains_key(&e.to) {
                    calls.push((e.to, 0));
                }
                continue;
            }
            let (i, low, _) = inside[&v];
            if i == low {
                let mut part = Vec::new();
                loop {
                    let x = stack.pop().unwrap();
                    inside.get_mut(&x).unwrap().2 = false;
                    part.push(x);
                    if x == v {
                        break;
                    }
                }
                out.push(part);
            }
        }
    }
    out
}

/// A part in which a fair run can stay forever without reaching the goal. Fair: everybody who wants the document has asked, all
/// storage and policy answers have come, every timer keeps firing, and messages arrive as `case.fair` says.
fn bad_part(g: &Graph, case: &Case) -> Option<Vec<u32>> {
    let start: Vec<u32> = (0..g.edges.len() as u32).filter(|i| !g.goal[*i as usize] && !g.waiting[*i as usize]).collect();
    let mut work: Vec<(Vec<u32>, u64)> = vec![(start, 0)];
    if !case.timers {
        // every message arrives: any circle is bad
        let has_circle = |p: &Vec<u32>| p.len() > 1 || g.edges[p[0] as usize].iter().any(|e| e.to == p[0]);
        return parts(g, &work[0].0, &|_, _| true).into_iter().find(has_circle);
    }
    while let Some((nodes, silent)) = work.pop() {
        // no message of the set `silent` may be made in this part
        let keep = |_: u32, e: &Edge| e.made & silent == 0;
        for part in parts(g, &nodes, &keep) {
            let inside: std::collections::HashSet<u32> = part.iter().copied().collect();
            let edges: Vec<Edge> = part
                .iter()
                .flat_map(|v| g.edges[*v as usize].iter().filter(|e| inside.contains(&e.to) && keep(*v, e)).copied())
                .collect();
            if !(0..case.has.len()).all(|i| edges.iter().any(|e| e.ev == Ev::Timer(i))) {
                continue;
            }
            let made = edges.iter().fold(0, |x, e| x | e.made);
            let got = edges.iter().fold(0, |x, e| x | e.got);
            let unfair = classes(case, case.fair).into_iter().filter(|c| made & c != 0 && got & c == 0).fold(0, |x, c| x | c);
            if unfair == 0 {
                return Some(part);
            }
            // a fair run that stays here must stop making these messages
            work.push((part, silent | unfair));
        }
    }
    None
}

/// Check that `digest` forgets nothing: reach each state in every way that the graph has (not only along `path`), and compare
/// what each event then leads to.
fn check_digest(g: &Graph, case: &Case) -> usize {
    let mut n = 0;
    for from in 0..g.edges.len() {
        let path = g.path(from as u32);
        for e in &g.edges[from] {
            if g.parent[e.to as usize].0 == from as u32 && g.parent[e.to as usize].1 == Some(e.ev) {
                continue;
            }
            let (mut p, other) = (path.clone(), g.path(e.to));
            p.push(e.ev);
            for ev in replay(case, &p).events() {
                let (mut x, mut y) = (replay(case, &p), replay(case, &other));
                x.apply(ev);
                y.apply(ev);
                assert!(x.digest() == y.digest(), "two different states look the same: {p:?} and {other:?}, then {ev:?}");
                n += 1;
            }
        }
    }
    n
}

/// In how many orders each user gets which answer from `Repo::find`, and how likely that is if each time one of the possible
/// next events is drawn, all with the same chance. (Only without circles in the graph, so NO_TIMER.)
fn answers(g: &Graph, case: &Case) -> String {
    let n = g.edges.len();
    let (mut before, mut orders) = (vec![0; n], vec![(0.0, 0.0); n]);
    g.edges.iter().flatten().for_each(|e| before[e.to as usize] += 1);
    let (mut next, mut out, mut seen) = (vec![0], BTreeMap::new(), 0);
    orders[0] = (1.0, 1.0);
    while let Some(i) = next.pop() {
        seen += 1;
        if g.edges[i].is_empty() {
            let w = replay(case, &g.path(i as u32));
            let say = |f: &(bool, Option<bool>)| match f {
                (false, _) => "-",
                (_, None) => "waits for ever",
                (_, Some(false)) => "nobody has it",
                (_, Some(true)) => "found",
            };
            let a: Vec<_> = w.nodes.iter().map(|n| n.find.iter().map(say).collect::<Vec<_>>().join("/")).collect();
            let o = out.entry(a.join(", ")).or_insert((0.0, 0.0, g.path(i as u32)));
            o.0 += orders[i].0;
            o.1 += orders[i].1;
        }
        for e in &g.edges[i] {
            let j = e.to as usize;
            orders[j].0 += orders[i].0;
            orders[j].1 += orders[i].1 / g.edges[i].len() as f64;
            before[j] -= 1;
            if before[j] == 0 {
                next.push(j);
            }
        }
    }
    assert_eq!(seen, n, "EARLY needs NO_TIMER");
    let all: f64 = out.values().map(|o| o.0).sum();
    out.iter().map(|(a, (k, chance, p))| format!("\n   [{a}] in {k} of {all} orders ({:.0}%), chance {:.0}%, e.g. {p:?}", 100.0 * k / all, 100.0 * chance)).collect()
}

struct Report {
    /// states without the goal in which nothing can happen any more
    stuck: Option<String>,
    bad: Option<String>,
    /// from a state with the goal, an event (other than an edit or a new connection) leads to one without it
    undone: Option<String>,
}

fn check(case: &Case) -> Report {
    let t = std::time::Instant::now();
    let g = explore(case, 3_000_000);
    let bad = bad_part(&g, case).map(|p| {
        let v = *p.iter().min().unwrap();
        let path = g.path(v);
        format!("{} states; one is reached by {path:?}", p.len())
    });
    let stuck = (0..g.edges.len())
        .find(|i| g.edges[*i].is_empty() && !g.goal[*i] && replay(case, &g.path(*i as u32)).events().is_empty())
        .map(|i| format!("{:?}", g.path(i as u32)));
    if std::env::var("EARLY").is_ok() {
        println!("{}: {}", case.name, answers(&g, case));
    }
    if std::env::var("DIGEST").is_ok() {
        println!("{}: {} comparisons of states that look the same", case.name, check_digest(&g, case));
    }
    let undone = (0..g.edges.len()).filter(|i| g.goal[*i]).find_map(|i| {
        g.edges[i]
            .iter()
            .find(|e| !g.goal[e.to as usize] && !matches!(e.ev, Ev::Edit(_) | Ev::Share(_) | Ev::Reconnect | Ev::Break(_) | Ev::Redial | Ev::Find(_) | Ev::Find2(_)))
            .map(|e| format!("{:?} then {:?}", g.path(i as u32), e.ev))
    });
    println!(
        "{}: {} states, {} steps, {} with the goal, {} steps left out (too many messages wait), {:.1?}\n   never ends: {}\n   stuck: {}\n   goal undone: {}",
        case.name,
        g.edges.len(),
        g.edges.iter().map(|e| e.len()).sum::<usize>(),
        g.goal.iter().filter(|x| **x).count(),
        g.left_out,
        t.elapsed(),
        bad.as_deref().unwrap_or("no"),
        stuck.as_deref().unwrap_or("no"),
        undone.as_deref().unwrap_or("no")
    );
    Report { stuck, bad, undone }
}

const RW: ShareConfig = ShareConfig::read_write();
const QUIET: ShareConfig = ShareConfig::read_write().with_announce(false);

/// Alice (0) asks; Bob (1) has the document.
fn base() -> Case {
    Case {
        name: "",
        has: vec![vec![], vec![(2, 1)]],
        second: None,
        share: vec![RW, QUIET],
        change: vec![],
        links: vec![(0, 1)],
        find: vec![0],
        slow: false,
        edit: vec![],
        reconnect: false,
        breaks: None,
        timers: true,
        fair: Fair::Timers,
        cap: 2,
    }
}

/// An author whose first change is wrongly contained in the Bloom filter of author 1's first change.
fn wrong_summary() -> u8 {
    let hash = |who| {
        let mut d = Automerge::new();
        edit(&mut d, who, 1);
        d.get_heads()[0]
    };
    let filter = automerge::sync::BloomFilter::from_hashes([hash(1)].iter());
    // authors from 10 on are used by `Ev::Edit`
    (20..=255).find(|w| filter.contains_hash(&hash(*w))).expect("no such author: use more")
}

fn cases() -> Vec<Case> {
    let (none, read) = (ShareConfig::none(), ShareConfig::read_only());
    let nobody = || Case { has: vec![vec![], vec![]], fair: Fair::EachKind, ..base() };
    let ring = || Case { links: vec![(0, 1), (1, 2), (2, 0)], has: vec![vec![]; 3], share: vec![RW; 3], find: vec![0, 1], fair: Fair::EachKind, ..base() };
    let rule = |a, b, change| Case { share: vec![a, b], change, ..base() };
    let three = || Case { links: vec![(0, 1), (1, 2)], share: vec![RW, RW, QUIET], ..base() };
    vec![
        Case { name: "a1 quiet holder", ..base() },
        Case { name: "a2 quiet holder, slow", slow: true, ..base() },
        Case { name: "a3 holder announces", share: vec![RW, RW], find: vec![0, 1], ..base() },
        Case { name: "a4 holder announces, slow", share: vec![RW, RW], find: vec![0, 1], slow: true, ..base() },
        Case { name: "a5 quiet holder, three changes", has: vec![vec![], vec![(2, 2), (3, 1)]], ..base() },
        Case { name: "a6 holder takes no changes", share: vec![RW, read], ..base() },
        Case { name: "a7 one takes no changes, the other is quiet", has: vec![vec![(1, 1)], vec![(2, 1)]], share: vec![read, QUIET], find: vec![0, 1], ..base() },
        Case { name: "b1 nobody has it", ..nobody() },
        Case { name: "b2 nobody has it, both ask", share: vec![RW, RW], find: vec![0, 1], ..nobody() },
        Case { name: "b3 nobody has it, slow", slow: true, ..nobody() },
        Case { name: "b4 holder refuses", share: vec![RW, none], fair: Fair::EachKind, ..base() },
        Case { name: "b5 nobody has it, both ask, one is quiet", find: vec![0, 1], ..nobody() },
        Case { name: "b6 nobody has it, both ask, slow", share: vec![RW, RW], find: vec![0, 1], slow: true, ..nobody() },
        Case { name: "b7 nobody has it, both ask, one takes nothing", share: vec![RW, read], find: vec![0, 1], ..nobody() },
        Case { name: "b8 nobody has it, both ask, one takes nothing, then does", share: vec![RW, read], find: vec![0, 1], change: vec![(1, RW)], ..nobody() },
        Case { name: "b9 nobody has it, both ask, one takes nothing any more", share: vec![RW, RW], find: vec![0, 1], change: vec![(1, read)], ..nobody() },
        Case { name: "c1 both have changes", has: vec![vec![(1, 1)], vec![(2, 1)]], share: vec![RW, RW], find: vec![0, 1], ..base() },
        Case { name: "c2 both have changes, one quiet", has: vec![vec![(1, 1)], vec![(2, 1)]], find: vec![0, 1], ..base() },
        Case { name: "c3 a wrong summary", has: vec![vec![(1, 1)], vec![(wrong_summary(), 1)]], find: vec![0, 1], ..base() },
        Case { name: "d1 edit by the holder", edit: vec![1], find: vec![0, 1], ..base() },
        Case { name: "d2 edits by both", edit: vec![0, 1], ..base() },
        Case { name: "e1 reconnect", reconnect: true, ..base() },
        Case { name: "e2 reconnect, slow", reconnect: true, slow: true, ..base() },
        Case { name: "e3 reconnect, holder announces", reconnect: true, share: vec![RW, RW], find: vec![0, 1], ..base() },
        Case { name: "e4 reconnect, nobody has it", reconnect: true, share: vec![RW, RW], find: vec![0, 1], ..nobody() },
        Case { name: "f1 three in a row", has: vec![vec![], vec![], vec![(2, 1)]], ..three() },
        Case { name: "f2 three in a row, nobody has it", has: vec![vec![], vec![], vec![]], fair: Fair::EachKind, ..three() },
        Case { name: "f3 three in a row, the middle has it", has: vec![vec![], vec![(2, 1)], vec![]], share: vec![RW, QUIET, RW], find: vec![0, 2], ..three() },
        Case { name: "f4 three in a row, the last has it, the others ask", links: vec![(1, 0), (0, 2)], has: vec![vec![], vec![], vec![(2, 1)]], find: vec![0, 1], ..three() },
        Case { name: "g1 the holder allows it later", fair: Fair::EachKind, ..rule(RW, none, vec![(1, RW)]) },
        Case { name: "g2 the holder allows it later, but quietly", fair: Fair::EachKind, ..rule(RW, none, vec![(1, QUIET)]) },
        Case { name: "g3 the holder forbids it", fair: Fair::EachKind, ..rule(RW, RW, vec![(1, none)]) },
        Case { name: "g4 the holder forbids it, then allows it", fair: Fair::EachKind, ..rule(RW, RW, vec![(1, none), (1, RW)]) },
        Case { name: "g5 the holder forbids it, then allows it quietly", fair: Fair::EachKind, ..rule(RW, QUIET, vec![(1, none), (1, QUIET)]) },
        Case { name: "g6 the asker takes no changes, then does", ..rule(read, QUIET, vec![(0, RW)]) },
        Case { name: "g7 the asker takes changes, then not", fair: Fair::EachKind, ..rule(RW, QUIET, vec![(0, read)]) },
        Case { name: "g8 quiet, then not, nobody has it", find: vec![0, 1], change: vec![(1, RW)], ..nobody() },
        Case { name: "g9 both have changes, one takes none, then does", has: vec![vec![(1, 1)], vec![(2, 1)]], find: vec![0, 1], ..rule(read, RW, vec![(0, RW)]) },
        Case { name: "ga the holder allows it later, slow", slow: true, fair: Fair::EachKind, ..rule(RW, none, vec![(1, RW)]) },
        Case { name: "gb the holder forbids it, nobody else has it, both ask", find: vec![0, 1], fair: Fair::EachKind, ..rule(RW, RW, vec![(1, none), (1, RW)]) },
        Case { name: "gc nobody has it, one forbids, then allows", share: vec![RW, RW], find: vec![0, 1], change: vec![(1, none), (1, RW)], ..nobody() },
        Case { name: "gd the holder forbids it, then allows it but takes no changes", fair: Fair::EachKind, ..rule(RW, RW, vec![(1, none), (1, read)]) },
        Case { name: "ge the same, quietly", fair: Fair::EachKind, ..rule(RW, QUIET, vec![(1, none), (1, read.with_announce(false))]) },
        Case { name: "h1 the asker loses the connection", breaks: Some(0), ..base() },
        Case { name: "h2 the holder loses the connection", breaks: Some(1), ..base() },
        Case { name: "h3 the asker loses the connection, holder announces", breaks: Some(0), share: vec![RW, RW], ..base() },
        Case { name: "h4 the holder loses the connection, holder announces", breaks: Some(1), share: vec![RW, RW], ..base() },
        Case { name: "h5 one side loses the connection, nobody has it", breaks: Some(0), share: vec![RW, RW], find: vec![0, 1], ..nobody() },
        Case { name: "h6 one side loses the connection, both have changes", breaks: Some(0), has: vec![vec![(1, 1)], vec![(2, 1)]], find: vec![0, 1], ..base() },
        Case { name: "i1 two documents, one on each side", share: vec![RW, RW], second: Some((vec![vec![(1, 1)], vec![]], vec![1])), ..base() },
        Case { name: "i2 two documents, both quiet at one side", second: Some((vec![vec![], vec![(3, 1)]], vec![0])), ..base() },
        Case { name: "i3 two documents, nobody has the second", second: Some((vec![vec![], vec![]], vec![0])), fair: Fair::EachKind, ..base() },
        Case { name: "i4 two documents, nobody has the first", second: Some((vec![vec![], vec![(2, 1)]], vec![0])), ..nobody() },
        Case { name: "k1 ring, nobody has it, two ask", ..ring() },
        Case { name: "k2 ring, one has it, the others ask", has: vec![vec![], vec![], vec![(2, 1)]], ..ring() },
    ]
}

/// CASE: part of a name; CAP: messages in a link; NO_TIMER: samod without the timeout, and nothing gets lost; EARLY: also count
/// the states in which a user is told that nobody has the document although somebody has it.
#[test]
#[ignore = "for use by hand; the big cases take minutes and need --release"]
fn explore_cases() {
    let timers = std::env::var("NO_TIMER").is_err();
    let pick = std::env::var("CASE").unwrap_or_default();
    let cap: Option<usize> = std::env::var("CAP").ok().and_then(|s| s.parse().ok());
    for c in cases() {
        // f4 has too many orders with the timeout, so it runs only without
        if c.name.contains(&pick) && !(timers && c.name.starts_with("f4")) {
            let r = check(&Case { cap: cap.unwrap_or(c.cap), timers, ..c });
            // (without the timeout a search in the cases b2, b5 and e4 can wait for ever)
            assert!(!timers || (r.bad, r.undone) == (None, None), "{}", c.name);
        }
    }
}

/// With the timeout, every fair run of the small cases reaches the goal, and the goal stays.
#[test]
fn small_cases_end() {
    for c in cases() {
        if ["a1", "a2", "a3", "a6", "a7", "b1", "b2", "b3", "b4", "b5", "e1", "e2", "e4", "g1", "g3", "g6", "g7", "h1", "i2"].iter().any(|n| c.name.starts_with(n)) {
            let r = check(&c);
            assert_eq!((r.bad, r.undone, r.stuck), (None, None, None), "{}", c.name);
        }
    }
}

/// The timer reaches each document of a computer: after every order of 6 events out of "find document 1, 2, 3", "connect", "tick",
/// each document that is there has got one timeout at every `n`-th tick, and none otherwise.
#[test]
fn timer_reaches_each_document() {
    let ids: Vec<_> = (0..3).map(|i| DocumentId::new(&mut rand::rngs::StdRng::seed_from_u64(i))).collect();
    for n in 1..=3u32 {
        for code in 0..5usize.pow(6) {
            let mut node = Node::new(0, &base());
            node.hub.set_sync_timeout_ticks(Some(n));
            let (mut ticks, mut rest) = (0, code);
            for _ in 0..6 {
                let (e, seen) = (rest % 5, node.timeouts_seen);
                rest /= 5;
                let net = &mut Vec::new();
                match e {
                    0..=2 => drop(node.hub_event(HubEvent::search_for_doc(ids[e].clone()).event, net)),
                    3 => {
                        let l = HubEvent::add_listener(ListenerConfig { url: url::Url::parse("test://l").unwrap() });
                        let Some(CommandResult::AddListener { listener_id }) = node.hub_event(l.event, net).pop() else { panic!() };
                        node.hub_event(HubEvent::create_listener_connection(listener_id, None).event, net);
                    }
                    _ => {
                        ticks += 1;
                        node.hub_event(HubEvent::tick(), net);
                    }
                }
                let due = e == 4 && ticks % n == 0;
                assert_eq!(node.timeouts_seen - seen, if due { node.actors.len() } else { 0 });
            }
        }
    }
}
