//! Every order of events, for small cases, on the real code.
//!
//! Two (or three) computers are run from the real `Hub` and the real `DocumentActor`s. Each has one document at most. The program
//! visits every state that they can get into by these events, in any order and any number:
//!   - the first message of a link arrives, or it is lost;
//!   - the sync timer of one computer fires (a hub tick, with a timeout of one tick);
//!   - and once each: somebody asks for the document, the storage answers, the share policy answers, somebody edits, the
//!     connection breaks and comes back.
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

fn doc_id() -> DocumentId {
    DocumentId::new(&mut rand::rngs::StdRng::seed_from_u64(7))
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
    Load(usize),
    Policy(usize),
    Edit(usize),
    Reconnect,
}

/// One case: what each computer has and does.
#[derive(Clone, Debug)]
struct Case {
    name: &'static str,
    /// changes in the storage of each computer: (author, number)
    has: Vec<Vec<(u8, i64)>>,
    share: Vec<ShareConfig>,
    links: Vec<(usize, usize)>,
    /// computers on which somebody asks for the document, at any time
    find: Vec<usize>,
    /// storage (or policy) answers at any time instead of at once
    slow: bool,
    edit: Vec<usize>,
    reconnect: bool,
    timers: bool,
    fair: Fair,
    cap: usize,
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
        let mut doc = Automerge::new();
        for &(who, n) in &case.has[i] {
            edit(&mut doc, who, n);
        }
        if !case.has[i].is_empty() {
            let key = StorageKey::snapshot_prefix(&doc_id()).with_component("x".into()).unwrap();
            storage.insert(key, doc.save());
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
            for (id, msg) in r.actor_messages {
                if matches!(msg.0, super::messages::HubToDocMsgPayload::SyncTimeout) {
                    self.timeouts_seen += 1;
                    assert!(told.insert(u32::from(id)), "one document was told twice");
                }
                let out = self.actors.get_mut(&u32::from(id)).unwrap().1.handle_message(*T0, msg).unwrap();
                self.doc_result(id, out, &mut todo);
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

    fn actor(&self) -> Option<&DocumentActor> {
        assert!(self.actors.len() <= 1);
        self.actors.values().next().map(|a| &a.1)
    }

    fn ready(&self) -> bool {
        self.actor().is_some_and(|a| a.is_document_ready())
    }

    fn heads(&self) -> Vec<automerge::ChangeHash> {
        let mut v = self.actor().map(|a| a.document().get_heads()).unwrap_or_default();
        v.sort();
        v
    }

    /// The user is told that nobody has the document.
    fn told_unavailable(&self) -> bool {
        self.hub.search_phase(&doc_id()).is_some_and(|phase| {
            matches!(&phase, DocSearchPhase::Searching(_))
                && crate::DocSearch { phase, pending_connections: Vec::new() }.is_currently_unavailable()
        })
    }

    fn digest(&self) -> String {
        let mut s = format!("{} {} ", self.held_load.len(), self.held_policy.len());
        if let Some(a) = self.actor() {
            s += &a.digest(&self.conns);
            s += &format!("{:?}", self.told_unavailable());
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
    made: u32,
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
        w.connect();
        w
    }

    /// Make all links, with a handshake that loses nothing.
    fn connect(&mut self) {
        self.net.clear();
        let url = |s: &str| url::Url::parse(s).unwrap();
        for (a, b) in self.case.links.clone() {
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
            if let Some((_, to)) = self.nodes[i].conns.iter().find(|x| x.0 == c) {
                self.net.get_mut(&(i, *to)).unwrap().push_back((m, timer));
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
            if !matches!(e, Ev::Edit(i) if !self.nodes[*i].ready()) {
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
            let q = self.net.get_mut(&l).unwrap();
            if e != Ev::Reconnect {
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
                    if !net.iter().any(|(d, _)| d == c)
                        && let Some(a) = n.actor()
                    {
                        assert!(a.may_be_silent(*c), "timer of {i} made no message:\n{}", n.digest());
                    }
                }
                self.send(i, net, true);
            }
            Ev::Find(i) => {
                self.command(i, HubEvent::search_for_doc(doc_id()));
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
                let (id, a) = n.actors.values_mut().next().unwrap();
                let id = *id;
                let out = a.with_document(*T0, |d| edit(d, 10 + i as u8, 1)).unwrap().actor_result;
                let (mut net, mut todo) = (Vec::new(), VecDeque::new());
                n.doc_result(id, out, &mut todo);
                n.finish(todo, &mut net);
                self.send(i, net, false);
            }
            Ev::Reconnect => {
                for n in &mut self.nodes {
                    // a policy question about the old connection is answered too late to matter
                    n.held_policy.clear();
                    for (c, _) in std::mem::take(&mut n.conns) {
                        n.hub_event(HubEvent::connection_lost(c), &mut Vec::new());
                    }
                }
                self.connect();
            }
        }
    }

    fn too_long(&self) -> bool {
        self.net.values().any(|q| q.len() > self.case.cap)
            || self.nodes.iter().any(|n| n.actor().is_some_and(|a| a.longest_wait() > self.case.cap))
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

    /// Everybody who asked, and everybody who has an open copy, has all changes; or, if nobody has the document, everybody who
    /// asked is told so.
    fn goal(&self) -> bool {
        let nobody = (0..self.nodes.len()).all(|i| self.case.has[i].is_empty() || self.case.share[i] == ShareConfig::none());
        let asked: Vec<_> = self.case.find.iter().map(|i| &self.nodes[*i]).collect();
        if self.once.iter().any(|e| matches!(e, Ev::Find(_))) {
            return false;
        }
        if nobody {
            return asked.iter().all(|n| n.told_unavailable());
        }
        let mut all = Automerge::new();
        for (i, n) in self.nodes.iter().enumerate() {
            if let Some(a) = n.actor() {
                all.merge(&mut a.document().clone()).unwrap();
            }
            let _ = i;
        }
        let mut h = all.get_heads();
        h.sort();
        !h.is_empty() && self.nodes.iter().all(|n| n.actor().is_none() || (n.ready() && n.heads() == h))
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

/// One bit for each link, kind of message, and whether a timer made it.
fn bit(case: &Case, link: (usize, usize), msg: &(Vec<u8>, bool)) -> u32 {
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
    1 << (6 * k + 2 * kind + msg.1 as usize)
}

/// The sets of messages of which some must arrive.
fn classes(case: &Case, fair: Fair) -> Vec<u32> {
    (0..2 * case.links.len())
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
    made: u32,
    got: u32,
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

type Next = (Ev, u32, u32, u128, bool, bool);

fn explore(case: &Case, limit: usize) -> Graph {
    let threads: usize = std::env::var("SMALL_CASES_THREADS").ok().and_then(|s| s.parse().ok()).unwrap_or(2);
    let w0 = World::new(case);
    let mut g = Graph { edges: vec![vec![]], goal: vec![w0.goal()], waiting: vec![!case.find.is_empty()], parent: vec![(0, None)], left_out: 0 };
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
                            || w.once.iter().any(|e| matches!(e, Ev::Find(_)));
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
    let mut work: Vec<(Vec<u32>, u32)> = vec![(start, 0)];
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
        // somebody has the document, but a user is told that nobody has it
        let early = |i: &usize| replay(case, &g.path(*i as u32)).nodes.iter().any(|n| n.told_unavailable());
        let early: Vec<_> = (0..g.edges.len()).filter(early).map(|i| g.path(i as u32)).collect();
        println!("{}: told too early in {} states; first: {:?}", case.name, early.len(), early.first());
    }
    if std::env::var("DIGEST").is_ok() {
        println!("{}: {} comparisons of states that look the same", case.name, check_digest(&g, case));
    }
    let undone = (0..g.edges.len()).filter(|i| g.goal[*i]).find_map(|i| {
        g.edges[i]
            .iter()
            .find(|e| !g.goal[e.to as usize] && !matches!(e.ev, Ev::Edit(_) | Ev::Reconnect | Ev::Find(_)))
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
        share: vec![RW, QUIET],
        links: vec![(0, 1)],
        find: vec![0],
        slow: false,
        edit: vec![],
        reconnect: false,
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
    let three = || Case { links: vec![(0, 1), (1, 2)], share: vec![RW, RW, QUIET], ..base() };
    vec![
        Case { name: "a1 quiet holder", ..base() },
        Case { name: "a2 quiet holder, slow", slow: true, ..base() },
        Case { name: "a3 holder announces", share: vec![RW, RW], find: vec![0, 1], ..base() },
        Case { name: "a4 holder announces, slow", share: vec![RW, RW], find: vec![0, 1], slow: true, ..base() },
        Case { name: "a5 quiet holder, three changes", has: vec![vec![], vec![(2, 2), (3, 1)]], ..base() },
        Case { name: "a6 holder takes no changes", share: vec![RW, read], ..base() },
        Case { name: "b1 nobody has it", ..nobody() },
        Case { name: "b2 nobody has it, both ask", share: vec![RW, RW], find: vec![0, 1], ..nobody() },
        Case { name: "b3 nobody has it, slow", slow: true, ..nobody() },
        Case { name: "b4 holder refuses", share: vec![RW, none], fair: Fair::EachKind, ..base() },
        Case { name: "b5 nobody has it, both ask, one is quiet", find: vec![0, 1], ..nobody() },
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
        if ["a1", "a2", "a3", "a6", "b1", "b2", "b3", "b4", "b5", "e1", "e2", "e4"].iter().any(|n| c.name.starts_with(n)) {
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
