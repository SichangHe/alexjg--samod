// FIXED model: proto.rs (vlm42) + Timeout step (clears sent_hashes and in_flight) + Edit guard (no queued change depends on a fresh local change).
// Automerge sync (commit 40063d6) two-peer protocol model + safety proof.
// Changes are ints; deps(c) < c; docs are dependency-closed sets; network = per-sender set of pending
// messages (receive may keep the message = duplicate, any pending message may be delivered = reorder,
// Drop removes = loss). Bloom filter = arbitrary superset of the true set (false positives allowed).
use vstd::prelude::*;
verus! {

pub struct Have { pub last_sync: ISet<int>, pub bloom: ISet<int> }
pub struct Msg { pub heads: ISet<int>, pub need: ISet<int>, pub have: Seq<Have>, pub changes: ISet<int> }
pub struct Peer {
    pub doc: ISet<int>, pub queue: ISet<int>, pub shared_heads: ISet<int>, pub last_sent_heads: ISet<int>,
    pub their_heads: Option<ISet<int>>, pub their_have: Option<Seq<Have>>, pub their_need: Option<ISet<int>>,
    pub sent_hashes: ISet<int>, pub in_flight: bool, pub have_responded: bool, pub needs_reset: bool,
}
pub struct World { pub peers: Seq<Peer>, pub net: Seq<ISet<Msg>> }
pub type Deps = spec_fn(int) -> ISet<int>;

pub open spec fn wf(d: Deps, n: int) -> bool {
    n >= 0 && forall|c: int, x: int| #[trigger] d(c).contains(x) ==> 0 <= x && x < c
}
pub open spec fn closed(d: Deps, s: ISet<int>) -> bool {
    forall|c: int, x: int| s.contains(c) && #[trigger] d(c).contains(x) ==> s.contains(x)
}
pub open spec fn bounded(s: ISet<int>, n: int) -> bool {
    forall|c: int| #[trigger] s.contains(c) ==> 0 <= c && c < n
}
pub open spec fn heads(d: Deps, s: ISet<int>) -> ISet<int> {
    ISet::new(|c: int| s.contains(c) && !(exists|c2: int| s.contains(c2) && #[trigger] d(c2).contains(c)))
}
pub open spec fn reach(d: Deps, h: ISet<int>, k: nat) -> ISet<int> decreases k {
    if k == 0 { h } else {
        let r = reach(d, h, (k - 1) as nat);
        ISet::new(|x: int| r.contains(x) || exists|y: int| r.contains(y) && #[trigger] d(y).contains(x))
    }
}
pub open spec fn closure(d: Deps, n: int, h: ISet<int>) -> ISet<int> { reach(d, h, n as nat) }
pub open spec fn walk(d: Deps, s: ISet<int>, q: ISet<int>, start: ISet<int>, k: nat) -> ISet<int> decreases k {
    if k == 0 { start.difference(s) } else {
        let r = walk(d, s, q, start, (k - 1) as nat);
        ISet::new(|x: int| r.contains(x)
            || (exists|y: int| r.contains(y) && q.contains(y) && #[trigger] d(y).contains(x) && !s.contains(x)))
    }
}
// missing_deps_from
pub open spec fn missing(d: Deps, n: int, s: ISet<int>, q: ISet<int>, start: ISet<int>) -> ISet<int> {
    walk(d, s, q, start, n as nat).difference(q)
}
pub open spec fn opt_set(o: Option<ISet<int>>) -> ISet<int> { match o { Some(s) => s, None => ISet::empty() } }
pub open spec fn must_reset(p: Peer) -> bool {
    match p.their_have { Some(h) => h.len() > 0 && !h[0].last_sync.subset_of(p.doc), None => false }
}
pub open spec fn all_last_sync(h: Seq<Have>) -> ISet<int> {
    ISet::new(|x: int| exists|i: int| 0 <= i < h.len() && #[trigger] h[i].last_sync.contains(x))
}
// get_hashes_to_send (bloom hits are "peer has it"; bloom misses and all their dependents are sent; plus need we have)
pub open spec fn hashes_to_send(d: Deps, n: int, s: ISet<int>, have: Seq<Have>, need: ISet<int>) -> ISet<int> {
    let need2 = need.intersect(s);
    if have.len() == 0 { need2 } else {
        let hs = s.difference(closure(d, n, all_last_sync(have)));
        let miss = ISet::new(|h: int| hs.contains(h) && forall|i: int| 0 <= i < have.len() ==> !(#[trigger] have[i].bloom.contains(h)));
        let sent = ISet::new(|h: int| hs.contains(h) && exists|m: int| miss.contains(m) && closure(d, n, ISet::empty().insert(h)).contains(m));
        need2.union(sent)
    }
}
pub open spec fn send_set(d: Deps, n: int, p: Peer) -> ISet<int> {
    match (p.their_have, p.their_need) {
        (Some(h), Some(nd)) => hashes_to_send(d, n, p.doc, h, nd).difference(p.sent_hashes),
        _ => ISet::empty(),
    }
}
// generate_sync_message returns None via the heads_equal branch
pub open spec fn report_in_sync(d: Deps, n: int, p: Peer) -> bool {
    let oh = heads(d, p.doc);
    !must_reset(p) && p.last_sent_heads == oh && p.have_responded && p.their_heads == Some(oh)
        && send_set(d, n, p) == ISet::<int>::empty()
}
// WHOLE DOCUMENT. Automerge may send its saved document instead of the single changes: every applied change plus everything
// still queued. It does so if the peer said that it has nothing, or if more than a third of all changes is to be sent (so at
// least one). `may_whole` is the part of this condition that the proofs need. The choice itself is left open: gen takes it if
// `bloom` contains -1. No change has the number -1, so this mark means nothing else, and "for every bloom" covers both choices.
pub open spec fn may_whole(d: Deps, n: int, p: Peer) -> bool { p.their_heads == Some(ISet::<int>::empty()) || send_set(d, n, p) != ISet::<int>::empty() }
#[verifier::opaque]
pub open spec fn whole(d: Deps, n: int, p: Peer, bloom: ISet<int>) -> bool { bloom.contains(-1) && may_whole(d, n, p) }
// the changes marked as sent, and the changes in the message
proof fn lemma_sends(d: Deps, n: int, p: Peer, bloom: ISet<int>)
    ensures sends(d, n, p, bloom).subset_of(p.doc), send_set(d, n, p).subset_of(sends(d, n, p, bloom)),
        sends(d, n, p, bloom).subset_of(carries(d, n, p, bloom)), carries(d, n, p, bloom).subset_of(p.doc.union(p.queue)),
        sends(d, n, p, bloom) == ISet::<int>::empty() ==> send_set(d, n, p) == ISet::<int>::empty(),
        whole(d, n, p, bloom) ==> may_whole(d, n, p),
{
    reveal(whole); lemma_send_subset(d, n, p);
    if sends(d, n, p, bloom) == ISet::<int>::empty() { assert(send_set(d, n, p) =~= ISet::<int>::empty()); }
}
pub open spec fn sends(d: Deps, n: int, p: Peer, bloom: ISet<int>) -> ISet<int> { if whole(d, n, p, bloom) { p.doc } else { send_set(d, n, p) } }
pub open spec fn carries(d: Deps, n: int, p: Peer, bloom: ISet<int>) -> ISet<int> { if whole(d, n, p, bloom) { p.doc.union(p.queue) } else { send_set(d, n, p) } }
pub open spec fn gen(d: Deps, n: int, p: Peer, bloom: ISet<int>, fake: bool) -> (Peer, Option<Msg>) {
    let oh = heads(d, p.doc);
    let need = missing(d, n, p.doc, p.queue, opt_set(p.their_heads));
    let have = if need.subset_of(opt_set(p.their_heads)) { seq![Have { last_sync: p.shared_heads, bloom: bloom }] } else { Seq::empty() };
    if must_reset(p) {
        (p, Some(Msg { heads: oh, need: ISet::empty(), have: Seq::empty(), changes: ISet::empty() }))
    } else {
        let send = sends(d, n, p, bloom);
        if p.last_sent_heads == oh && p.have_responded
            && ((p.their_heads == Some(oh) && send == ISet::<int>::empty()) || p.in_flight) {
            (p, None)
        } else {
            let hts = if p.needs_reset && fake { ISet::empty() } else { oh };
            let p2 = Peer { last_sent_heads: oh, sent_hashes: p.sent_hashes.union(send), in_flight: true,
                            have_responded: true, needs_reset: false, ..p };
            (p2, Some(Msg { heads: hts, need: need, have: have, changes: carries(d, n, p, bloom) }))
        }
    }
}
// drain of the change queue: maximal dependency-closed extension using pool
pub open spec fn drain_ok(d: Deps, s: ISet<int>, pool: ISet<int>, s2: ISet<int>) -> bool {
    s.subset_of(s2) && s2.subset_of(s.union(pool)) && closed(d, s2)
        && forall|c: int| pool.contains(c) && !s2.contains(c) ==> !(d(c).subset_of(s2))
}
pub open spec fn recv(d: Deps, n: int, p: Peer, m: Msg, s2: ISet<int>) -> Peer {
    let before = heads(d, p.doc);
    let pool = p.queue.union(m.changes);
    let newheads = heads(d, s2);
    let sh1 = if m.changes != ISet::<int>::empty() { newheads.difference(before).union(p.shared_heads.intersect(newheads)) } else { p.shared_heads };
    let known = m.heads.intersect(s2);
    let sent1 = p.sent_hashes.difference(closure(d, n, known));
    let lsh1 = if m.changes == ISet::<int>::empty() && m.heads == before { m.heads } else { p.last_sent_heads };
    let all_known = known == m.heads;
    let sh2 = if all_known { m.heads } else { sh1.union(known) };
    let wipe = all_known && m.heads == ISet::<int>::empty();
    Peer { doc: s2, queue: pool.difference(s2), shared_heads: sh2,
           last_sent_heads: if wipe { ISet::empty() } else { lsh1 },
           their_heads: Some(m.heads), their_have: Some(m.have), their_need: Some(m.need),
           sent_hashes: if wipe { ISet::empty() } else { sent1 },
           in_flight: false, have_responded: p.have_responded, needs_reset: p.needs_reset }
}

pub enum Step {
    Edit { who: int, c: int },
    Gen { who: int, bloom: ISet<int>, fake: bool },
    Recv { who: int, m: Msg, s2: ISet<int>, keep: bool },
    Drop { who: int, m: Msg },
    SetReset { who: int },
    Timeout { who: int },
}
pub open spec fn guard(d: Deps, n: int, w: World, st: Step) -> bool {
    match st {
        Step::Edit { who, c } => {
            let p = w.peers[who];
            (who == 0 || who == 1) && 0 <= c && c < n && !p.doc.contains(c) && !p.queue.contains(c)
            && d(c).subset_of(p.doc)
            && (forall|y: int| #[trigger] p.queue.contains(y) ==> !d(y).contains(c))
        }
        Step::Gen { who, bloom, fake } => {
            let p = w.peers[who];
            (who == 0 || who == 1)
            && p.doc.difference(closure(d, n, p.shared_heads)).subset_of(bloom)
        }
        Step::Recv { who, m, s2, keep } => {
            let p = w.peers[who];
            (who == 0 || who == 1) && w.net[1 - who].contains(m)
            && bounded(p.queue.union(m.changes), n) && drain_ok(d, p.doc, p.queue.union(m.changes), s2)
            && (m.changes == ISet::<int>::empty() ==> s2 == p.doc)
        }
        Step::Drop { who, m } => (who == 0 || who == 1) && w.net[who].contains(m),
        Step::SetReset { who } => who == 0 || who == 1,
        Step::Timeout { who } => who == 0 || who == 1,
    }
}
// THE FIX: on timeout, forget what we believe is in flight and what we believe was sent.
pub open spec fn tmo(p: Peer) -> Peer { Peer { sent_hashes: ISet::empty(), in_flight: false, ..p } }
pub open spec fn apply(d: Deps, n: int, w: World, st: Step) -> World {
    match st {
        Step::Edit { who, c } => {
            let p = w.peers[who];
            World { peers: w.peers.update(who, Peer { doc: p.doc.insert(c), ..p }), net: w.net }
        }
        Step::Gen { who, bloom, fake } => {
            let p = w.peers[who];
            let r = gen(d, n, p, bloom, fake);
            World { peers: w.peers.update(who, r.0),
                    net: match r.1 { Some(m) => w.net.update(who, w.net[who].insert(m)), None => w.net } }
        }
        Step::Recv { who, m, s2, keep } => {
            let p = w.peers[who];
            World { peers: w.peers.update(who, recv(d, n, p, m, s2)),
                    net: if keep { w.net } else { w.net.update(1 - who, w.net[1 - who].remove(m)) } }
        }
        Step::Drop { who, m } => World { peers: w.peers, net: w.net.update(who, w.net[who].remove(m)) },
        Step::SetReset { who } => {
            let p = w.peers[who];
            World { peers: w.peers.update(who, Peer { needs_reset: true, ..p }), net: w.net }
        }
        Step::Timeout { who } => {
            let p = w.peers[who];
            World { peers: w.peers.update(who, tmo(p)), net: w.net }
        }
    }
}
pub open spec fn next(d: Deps, n: int, w: World, st: Step, w2: World) -> bool {
    guard(d, n, w, st) && w2 == apply(d, n, w, st)
}
pub open spec fn init_peer() -> Peer {
    Peer { doc: ISet::empty(), queue: ISet::empty(), shared_heads: ISet::empty(), last_sent_heads: ISet::empty(),
           their_heads: None, their_have: Some(Seq::empty()), their_need: None, sent_hashes: ISet::empty(),
           in_flight: false, have_responded: false, needs_reset: false }
}
pub open spec fn init(w: World) -> bool {
    w.peers == seq![init_peer(), init_peer()] && w.net == seq![ISet::<Msg>::empty(), ISet::<Msg>::empty()]
}
pub open spec fn reachable(d: Deps, n: int, w: World, k: nat) -> bool decreases k {
    if k == 0 { init(w) } else {
        exists|w0: World, st: Step| reachable(d, n, w0, (k - 1) as nat) && next(d, n, w0, st, w)
    }
}

// ---------- safety ----------
pub open spec fn peer_inv(d: Deps, n: int, w: World, i: int) -> bool {
    let p = w.peers[i];
    let o = w.peers[1 - i];
    closed(d, p.doc) && bounded(p.doc, n)
    && (forall|m: Msg| #[trigger] w.net[i].contains(m) ==> exists|t: ISet<int>|
          closed(d, t) && bounded(t, n) && t.subset_of(p.doc) && heads(d, t) == m.heads)
    && (match p.their_heads { None => true, Some(h) => exists|t: ISet<int>|
          closed(d, t) && bounded(t, n) && t.subset_of(o.doc) && heads(d, t) == h })
}
pub open spec fn inv(d: Deps, n: int, w: World) -> bool {
    w.peers.len() == 2 && w.net.len() == 2 && peer_inv(d, n, w, 0) && peer_inv(d, n, w, 1)
}

// heads determine a closed set
proof fn lemma_sub(d: Deps, n: int, s: ISet<int>, t: ISet<int>, c: int)
    requires wf(d, n), closed(d, s), closed(d, t), bounded(s, n), bounded(t, n), heads(d, s) == heads(d, t), s.contains(c),
    ensures t.contains(c),
    decreases n - c,
{
    if heads(d, s).contains(c) {
        assert(heads(d, t).contains(c));
    } else {
        let c2 = choose|c2: int| s.contains(c2) && #[trigger] d(c2).contains(c);
        assert(c < c2);
        lemma_sub(d, n, s, t, c2);
        assert(t.contains(c));
    }
}
pub proof fn lemma_heads_determine(d: Deps, n: int, s: ISet<int>, t: ISet<int>)
    requires wf(d, n), closed(d, s), closed(d, t), bounded(s, n), bounded(t, n), heads(d, s) == heads(d, t),
    ensures s == t,
{
    assert forall|c: int| s.contains(c) implies t.contains(c) by { lemma_sub(d, n, s, t, c); }
    assert forall|c: int| t.contains(c) implies s.contains(c) by { lemma_sub(d, n, t, s, c); }
    assert(s =~= t);
}

pub proof fn lemma_init(d: Deps, n: int, w: World)
    requires wf(d, n), init(w), ensures inv(d, n, w),
{
    assert(w.peers.len() == 2);
    assert(w.net[0] == ISet::<Msg>::empty());
    assert(w.net[1] == ISet::<Msg>::empty());
    let e = ISet::<int>::empty();
    assert(closed(d, e)); assert(bounded(e, n));
}

// gen keeps docs and only emits messages whose heads are the heads of a closed sub-doc
proof fn lemma_step(d: Deps, n: int, w: World, st: Step, w2: World)
    requires wf(d, n), inv(d, n, w), next(d, n, w, st, w2), ensures inv(d, n, w2),
{
    let e = ISet::<int>::empty();
    assert(closed(d, e) && bounded(e, n));
    match st {
        Step::Edit { who, c } => {
            let p = w.peers[who];
            let nd = p.doc.insert(c);
            assert(closed(d, nd)) by {
                assert forall|a: int, x: int| nd.contains(a) && #[trigger] d(a).contains(x) implies nd.contains(x) by {
                    if a == c { assert(d(c).subset_of(p.doc)); assert(p.doc.contains(x)); }
                }
            }
            assert(bounded(nd, n));
            assert(w2.peers.len() == 2 && w2.net == w.net);
            assert forall|i: int| 0 <= i < 2 implies peer_inv(d, n, w2, i) by {
                assert(w2.peers[i] == if i == who { Peer { doc: nd, ..p } } else { w.peers[i] });
            }
        }
        Step::Gen { who, bloom, fake } => {
            let p = w.peers[who];
            let r = gen(d, n, p, bloom, fake);
            assert(r.0.doc == p.doc);
            assert(w2.peers.len() == 2);
            assert forall|i: int| 0 <= i < 2 implies peer_inv(d, n, w2, i) by {
                assert(w2.peers[i] == if i == who { r.0 } else { w.peers[i] });
                assert(w2.peers[1 - i] == if 1 - i == who { r.0 } else { w.peers[1 - i] });
                if i == who {
                    if let Some(m) = r.1 {
                        assert(w2.net[i] == w.net[i].insert(m));
                        assert(m.heads == heads(d, p.doc) || m.heads == e || m.heads == heads(d, p.doc));
                        assert(heads(d, e) == e) by { assert(heads(d, e) =~= e); }
                    }
                    assert forall|m2: Msg| #[trigger] w2.net[i].contains(m2) implies exists|t: ISet<int>|
                        closed(d, t) && bounded(t, n) && t.subset_of(p.doc) && heads(d, t) == m2.heads by {
                        if w.net[i].contains(m2) { } else {
                            assert(Some(m2) == r.1);
                            if m2.heads == heads(d, p.doc) {
                                assert(p.doc.subset_of(p.doc));
                            } else {
                                assert(m2.heads == e);
                                assert(heads(d, e) == e) by { assert(heads(d, e) =~= e); }
                                assert(e.subset_of(p.doc));
                            }
                        }
                    }
                } else {
                    assert(w2.net[i] == w.net[i]);
                }
            }
        }
        Step::Recv { who, m, s2, keep } => {
            let p = w.peers[who];
            let q = 1 - who;
            let p2 = recv(d, n, p, m, s2);
            assert(p2.doc == s2);
            assert(bounded(s2, n)) by {
                assert forall|c: int| s2.contains(c) implies 0 <= c && c < n by {
                    assert(p.doc.contains(c) || p.queue.union(m.changes).contains(c));
                }
            }
            assert(w2.peers.len() == 2);
            assert forall|i: int| 0 <= i < 2 implies peer_inv(d, n, w2, i) by {
                assert(w2.peers[i] == if i == who { p2 } else { w.peers[i] });
                assert(w2.peers[1 - i] == if 1 - i == who { p2 } else { w.peers[1 - i] });
                if i == who {
                    assert(w2.net[i] == w.net[i]);
                    assert forall|m2: Msg| #[trigger] w2.net[i].contains(m2) implies exists|t: ISet<int>|
                        closed(d, t) && bounded(t, n) && t.subset_of(s2) && heads(d, t) == m2.heads by {
                        let t = choose|t: ISet<int>| closed(d, t) && bounded(t, n) && t.subset_of(p.doc) && heads(d, t) == m2.heads;
                        assert(t.subset_of(s2));
                    }
                    // their_heads of receiver
                    assert(w.net[q].contains(m));
                    assert(peer_inv(d, n, w, q));
                    let t = choose|t: ISet<int>| closed(d, t) && bounded(t, n) && t.subset_of(w.peers[q].doc) && heads(d, t) == m.heads;
                    assert(closed(d, t) && bounded(t, n) && t.subset_of(w.peers[q].doc) && heads(d, t) == m.heads);
                } else {
                    // other peer: its net and its their_heads (witness inside p.doc subset s2)
                    if keep { assert(w2.net[i] == w.net[i]); } else { assert(w2.net[i] == w.net[i].remove(m)); }
                    assert forall|m2: Msg| #[trigger] w2.net[i].contains(m2) implies w.net[i].contains(m2) by {}
                    match w.peers[i].their_heads {
                        None => {},
                        Some(h) => {
                            let t = choose|t: ISet<int>| closed(d, t) && bounded(t, n) && t.subset_of(p.doc) && heads(d, t) == h;
                            assert(t.subset_of(s2));
                        }
                    }
                }
            }
        }
        Step::Drop { who, m } => {
            assert(w2.peers == w.peers);
            assert forall|i: int| 0 <= i < 2 implies peer_inv(d, n, w2, i) by {
                assert forall|m2: Msg| #[trigger] w2.net[i].contains(m2) implies w.net[i].contains(m2) by {
                    if i == who { assert(w2.net[i] == w.net[i].remove(m)); } else { assert(w2.net[i] == w.net[i]); }
                }
            }
        }
        Step::SetReset { who } => {
            let p = w.peers[who];
            assert(w2.net == w.net);
            assert forall|i: int| 0 <= i < 2 implies peer_inv(d, n, w2, i) by {
                assert(w2.peers[i] == if i == who { Peer { needs_reset: true, ..p } } else { w.peers[i] });
                assert(w2.peers[1 - i] == if 1 - i == who { Peer { needs_reset: true, ..p } } else { w.peers[1 - i] });
            }
        }
        Step::Timeout { who } => {
            let p = w.peers[who];
            assert(w2.net == w.net);
            assert forall|i: int| 0 <= i < 2 implies peer_inv(d, n, w2, i) by {
                assert(w2.peers[i] == if i == who { tmo(p) } else { w.peers[i] });
                assert(w2.peers[1 - i] == if 1 - i == who { tmo(p) } else { w.peers[1 - i] });
            }
        }
    }
}

// every reachable world satisfies inv (any number of drops, duplicates, reorderings)
pub proof fn theorem_inv_reachable(d: Deps, n: int, w: World, k: nat)
    requires wf(d, n), reachable(d, n, w, k), ensures inv(d, n, w),
    decreases k,
{
    if k == 0 { lemma_init(d, n, w); } else {
        reveal_with_fuel(reachable, 2);
        assert(reachable(d, n, w, k) == (exists|w0: World, st: Step| reachable(d, n, w0, (k - 1) as nat) && next(d, n, w0, st, w)));
        assert(exists|w0: World, st: Step| #[trigger] reachable(d, n, w0, (k - 1) as nat) && #[trigger] next(d, n, w0, st, w));
        let (w0, st) = choose|w0: World, st: Step| #[trigger] reachable(d, n, w0, (k - 1) as nat) && #[trigger] next(d, n, w0, st, w);
        theorem_inv_reachable(d, n, w0, (k - 1) as nat);
        lemma_step(d, n, w0, st, w);
    }
}

// SAFETY: if both peers would answer None through the heads_equal branch, their change sets are identical.
pub proof fn theorem_safety(d: Deps, n: int, w: World, k: nat)
    requires wf(d, n), reachable(d, n, w, k),
        report_in_sync(d, n, w.peers[0]), report_in_sync(d, n, w.peers[1]),
    ensures w.peers[0].doc == w.peers[1].doc,
{
    theorem_inv_reachable(d, n, w, k);
    let a = w.peers[0]; let b = w.peers[1];
    let ta = choose|t: ISet<int>| closed(d, t) && bounded(t, n) && t.subset_of(b.doc) && heads(d, t) == heads(d, a.doc);
    let tb = choose|t: ISet<int>| closed(d, t) && bounded(t, n) && t.subset_of(a.doc) && heads(d, t) == heads(d, b.doc);
    lemma_heads_determine(d, n, a.doc, ta);
    lemma_heads_determine(d, n, b.doc, tb);
    assert(a.doc =~= b.doc);
}



// =====================================================================================
// Part 2: extra invariant (needed by liveness).  xinv holds in every reachable world.
// =====================================================================================
pub open spec fn xinv_p(d: Deps, n: int, w: World, i: int) -> bool {
    let p = w.peers[i];
    let o = w.peers[1 - i];
    bounded(p.queue, n) && p.queue.subset_of(o.doc)
    && (forall|c: int| #[trigger] p.queue.contains(c) ==> !p.doc.contains(c) && !d(c).subset_of(p.doc))
    && p.shared_heads.subset_of(o.doc)
    && (match p.their_have { Some(h) => forall|k: int| 0 <= k < h.len() ==> #[trigger] h[k].last_sync.subset_of(p.doc), None => true })
    && (forall|m: Msg| #[trigger] w.net[i].contains(m) ==>
          m.changes.subset_of(p.doc.union(o.doc)) && bounded(m.changes, n)
          && (forall|k: int| 0 <= k < m.have.len() ==> #[trigger] m.have[k].last_sync.subset_of(o.doc)))
}
pub open spec fn xinv(d: Deps, n: int, w: World) -> bool {
    w.peers.len() == 2 && w.net.len() == 2 && xinv_p(d, n, w, 0) && xinv_p(d, n, w, 1)
}
pub open spec fn sinv(d: Deps, n: int, w: World) -> bool { inv(d, n, w) && xinv(d, n, w) }

pub proof fn lemma_xinit(d: Deps, n: int, w: World)
    requires init(w), ensures xinv(d, n, w),
{
    assert(w.net[0] == ISet::<Msg>::empty());
    assert(w.net[1] == ISet::<Msg>::empty());
    let e = ISet::<int>::empty();
    assert(bounded(e, n));
    assert(e.subset_of(e));
}

proof fn lemma_gen_props(d: Deps, n: int, p: Peer, bloom: ISet<int>, fake: bool)
    ensures
        gen(d, n, p, bloom, fake).0.doc == p.doc, gen(d, n, p, bloom, fake).0.queue == p.queue,
        gen(d, n, p, bloom, fake).0.shared_heads == p.shared_heads,
        gen(d, n, p, bloom, fake).0.their_have == p.their_have,
        gen(d, n, p, bloom, fake).1 is Some ==> ({
            let m = gen(d, n, p, bloom, fake).1.unwrap();
            m.changes.subset_of(p.doc.union(p.queue))
            && (forall|k: int| 0 <= k < m.have.len() ==> #[trigger] m.have[k].last_sync.subset_of(p.shared_heads))
        }),
{
    lemma_sends(d, n, p, bloom);
    let r = gen(d, n, p, bloom, fake);
    if r.1 is Some {
        let m = r.1.unwrap();
        assert(m.changes.subset_of(p.doc.union(p.queue)));
        assert forall|k: int| 0 <= k < m.have.len() implies #[trigger] m.have[k].last_sync.subset_of(p.shared_heads) by {
            assert(m.have[k].last_sync == p.shared_heads);
        }
    }
}
proof fn lemma_send_subset(d: Deps, n: int, p: Peer)
    ensures send_set(d, n, p).subset_of(p.doc),
{
    match (p.their_have, p.their_need) {
        (Some(h), Some(nd)) => {
            let hts = hashes_to_send(d, n, p.doc, h, nd);
            assert(hts.subset_of(p.doc)) by {
                assert forall|x: int| hts.contains(x) implies p.doc.contains(x) by {}
            }
        }
        _ => {}
    }
}
proof fn sub_tr(a: ISet<int>, b: ISet<int>, c: ISet<int>)
    requires a.subset_of(b), b.subset_of(c), ensures a.subset_of(c),
{
    assert forall|x: int| a.contains(x) implies c.contains(x) by { assert(b.contains(x)); }
}
proof fn lemma_newheads(d: Deps, s: ISet<int>, s2: ISet<int>, c: int)
    requires s.subset_of(s2), heads(d, s2).contains(c), !heads(d, s).contains(c), ensures !s.contains(c),
{
    if s.contains(c) {
        assert(s2.contains(c));
        assert(!exists|c2: int| s2.contains(c2) && #[trigger] d(c2).contains(c));
        assert(heads(d, s).contains(c));
    }
}

pub proof fn lemma_xstep(d: Deps, n: int, w: World, st: Step, w2: World)
    requires wf(d, n), inv(d, n, w), xinv(d, n, w), next(d, n, w, st, w2), ensures xinv(d, n, w2),
{
    lemma_step(d, n, w, st, w2);
    assert(w2.peers.len() == 2 && w2.net.len() == 2);
    match st {
        Step::Edit { who, c } => {
            let p = w.peers[who];
            let nd = p.doc.insert(c);
            assert forall|i: int| 0 <= i < 2 implies xinv_p(d, n, w2, i) by {
                assert(w2.peers[i] == if i == who { Peer { doc: nd, ..p } } else { w.peers[i] });
                assert(w2.peers[1 - i] == if 1 - i == who { Peer { doc: nd, ..p } } else { w.peers[1 - i] });
                assert(w2.net == w.net);
                let pi = w.peers[i]; let oi = w.peers[1 - i];
                assert(p.doc.subset_of(nd));
                assert(pi.queue.subset_of(oi.doc));
                assert(pi.shared_heads.subset_of(oi.doc));
                assert(w2.peers[i].queue == pi.queue && w2.peers[i].shared_heads == pi.shared_heads);
                assert(oi.doc.subset_of(w2.peers[1 - i].doc)) by {
                    if 1 - i == who { } else { assert(w2.peers[1 - i] == oi); }
                }
                sub_tr(pi.queue, oi.doc, w2.peers[1 - i].doc);
                sub_tr(pi.shared_heads, oi.doc, w2.peers[1 - i].doc);
                assert(pi.doc.subset_of(w2.peers[i].doc)) by { if i == who { } else { assert(w2.peers[i] == pi); } }
                match pi.their_have { Some(h) => {
                    assert forall|k: int| 0 <= k < h.len() implies #[trigger] h[k].last_sync.subset_of(w2.peers[i].doc) by {
                        sub_tr(h[k].last_sync, pi.doc, w2.peers[i].doc);
                    } }, None => {} }
                assert forall|y: int| #[trigger] w2.peers[i].queue.contains(y) implies !w2.peers[i].doc.contains(y) && !d(y).subset_of(w2.peers[i].doc) by {
                    if i == who {
                        assert(pi.queue.contains(y));
                        assert(!d(y).contains(c));
                        if d(y).subset_of(nd) {
                            assert forall|x: int| d(y).contains(x) implies p.doc.contains(x) by { assert(nd.contains(x)); assert(x != c); }
                        }
                    }
                }
                assert forall|m: Msg| #[trigger] w2.net[i].contains(m) implies
                    m.changes.subset_of(w2.peers[i].doc.union(w2.peers[1 - i].doc)) && bounded(m.changes, n)
                    && (forall|k: int| 0 <= k < m.have.len() ==> #[trigger] m.have[k].last_sync.subset_of(w2.peers[1 - i].doc)) by {
                    assert(w.net[i].contains(m));
                    sub_tr(m.changes, pi.doc.union(oi.doc), w2.peers[i].doc.union(w2.peers[1 - i].doc));
                    assert forall|k: int| 0 <= k < m.have.len() implies #[trigger] m.have[k].last_sync.subset_of(w2.peers[1 - i].doc) by {
                        sub_tr(m.have[k].last_sync, oi.doc, w2.peers[1 - i].doc);
                    }
                }
            }
        }
        Step::Gen { who, bloom, fake } => {
            let p = w.peers[who];
            let r = gen(d, n, p, bloom, fake);
            lemma_gen_props(d, n, p, bloom, fake);
            assert forall|i: int| 0 <= i < 2 implies xinv_p(d, n, w2, i) by {
                assert(w2.peers[i] == if i == who { r.0 } else { w.peers[i] });
                assert(w2.peers[1 - i] == if 1 - i == who { r.0 } else { w.peers[1 - i] });
                assert forall|m: Msg| #[trigger] w2.net[i].contains(m) implies
                    m.changes.subset_of(w2.peers[i].doc.union(w2.peers[1 - i].doc)) && bounded(m.changes, n)
                    && (forall|k: int| 0 <= k < m.have.len() ==> #[trigger] m.have[k].last_sync.subset_of(w2.peers[1 - i].doc)) by {
                    if i == who {
                        match r.1 {
                            Some(m0) => {
                                assert(w2.net[i] == w.net[i].insert(m0));
                                if m0 == m {
                                    assert(m.changes.subset_of(p.doc.union(p.queue)));
                                    assert forall|x: int| m.changes.contains(x) implies 0 <= x && x < n by {
                                        assert(p.doc.contains(x) || p.queue.contains(x));
                                    }
                                    assert forall|k: int| 0 <= k < m.have.len() implies #[trigger] m.have[k].last_sync.subset_of(w2.peers[1 - i].doc) by {
                                        assert(m.have[k].last_sync.subset_of(p.shared_heads));
                                    }
                                } else { assert(w.net[i].contains(m)); }
                            }
                            None => { assert(w2.net[i] == w.net[i]); }
                        }
                    } else { assert(w2.net[i] == w.net[i]); assert(w.net[i].contains(m)); }
                }
            }
        }
        Step::Recv { who, m, s2, keep } => {
            let p = w.peers[who];
            let q = 1 - who;
            let p2 = recv(d, n, p, m, s2);
            assert(w.net[q].contains(m));
            assert(m.changes.subset_of(w.peers[q].doc.union(p.doc)) && bounded(m.changes, n));
            assert(p.doc.subset_of(s2));
            let pool = p.queue.union(m.changes);
            assert(pool.subset_of(w.peers[q].doc.union(p.doc))) by {
                assert forall|x: int| pool.contains(x) implies w.peers[q].doc.union(p.doc).contains(x) by {
                    if p.queue.contains(x) { assert(p.queue.subset_of(w.peers[q].doc)); }
                }
            }
            let t = choose|t: ISet<int>| closed(d, t) && bounded(t, n) && t.subset_of(w.peers[q].doc) && heads(d, t) == m.heads;
            assert(m.heads.subset_of(w.peers[q].doc)) by {
                assert forall|x: int| m.heads.contains(x) implies w.peers[q].doc.contains(x) by {
                    assert(heads(d, t).contains(x)); assert(t.contains(x));
                }
            }
            assert(p2.shared_heads.subset_of(w.peers[q].doc)) by {
                let before = heads(d, p.doc);
                let newheads = heads(d, s2);
                let known = m.heads.intersect(s2);
                assert forall|x: int| p2.shared_heads.contains(x) implies w.peers[q].doc.contains(x) by {
                    if known == m.heads {
                        assert(p2.shared_heads == m.heads);
                    } else {
                        if m.changes != ISet::<int>::empty() {
                            if newheads.difference(before).contains(x) {
                                lemma_newheads(d, p.doc, s2, x);
                                assert(s2.contains(x));
                                assert(pool.contains(x));
                            }
                        }
                    }
                }
            }
            assert forall|i: int| 0 <= i < 2 implies xinv_p(d, n, w2, i) by {
                assert(w2.peers[i] == if i == who { p2 } else { w.peers[i] });
                assert(w2.peers[1 - i] == if 1 - i == who { p2 } else { w.peers[1 - i] });
                if i == who {
                    assert(w2.net[i] == w.net[i]);
                    assert(p2.queue == pool.difference(s2));
                    assert forall|x: int| #[trigger] p2.queue.contains(x) implies 0 <= x && x < n by {
                        assert(bounded(pool, n)); assert(pool.contains(x));
                    }
                    assert forall|x: int| #[trigger] p2.queue.contains(x) implies !p2.doc.contains(x) && !d(x).subset_of(p2.doc) by {
                        assert(pool.contains(x) && !s2.contains(x));
                    }
                    assert(p2.queue.subset_of(w.peers[q].doc));
                    match p2.their_have { Some(h) => {
                        assert forall|k: int| 0 <= k < h.len() implies #[trigger] h[k].last_sync.subset_of(p2.doc) by {
                            assert(m.have[k].last_sync.subset_of(w.peers[who].doc));
                            assert(h == m.have);
                        } }, None => {} }
                    assert forall|m2: Msg| #[trigger] w2.net[i].contains(m2) implies
                        m2.changes.subset_of(p2.doc.union(w2.peers[1 - i].doc)) && bounded(m2.changes, n)
                        && (forall|k: int| 0 <= k < m2.have.len() ==> #[trigger] m2.have[k].last_sync.subset_of(w2.peers[1 - i].doc)) by {
                        assert(w.net[i].contains(m2));
                    }
                } else {
                    assert forall|x: int| w2.peers[i].queue.contains(x) implies w2.peers[1 - i].doc.contains(x) by {
                        assert(w.peers[i].queue.subset_of(w.peers[1 - i].doc));
                    }
                    assert(w.peers[i].shared_heads.subset_of(s2));
                    assert forall|m2: Msg| #[trigger] w2.net[i].contains(m2) implies
                        m2.changes.subset_of(w2.peers[i].doc.union(w2.peers[1 - i].doc)) && bounded(m2.changes, n)
                        && (forall|k: int| 0 <= k < m2.have.len() ==> #[trigger] m2.have[k].last_sync.subset_of(w2.peers[1 - i].doc)) by {
                        assert(w.net[i].contains(m2));
                        if keep { assert(w2.net[i] == w.net[i]); } else { assert(w2.net[i] == w.net[i].remove(m)); }
                        assert forall|k: int| 0 <= k < m2.have.len() implies #[trigger] m2.have[k].last_sync.subset_of(w2.peers[1 - i].doc) by {
                            assert(m2.have[k].last_sync.subset_of(w.peers[1 - i].doc));
                        }
                    }
                }
            }
        }
        Step::Drop { who, m } => {
            assert(w2.peers == w.peers);
            assert forall|i: int| 0 <= i < 2 implies xinv_p(d, n, w2, i) by {
                assert forall|m2: Msg| #[trigger] w2.net[i].contains(m2) implies w.net[i].contains(m2) by {
                    if i == who { assert(w2.net[i] == w.net[i].remove(m)); } else { assert(w2.net[i] == w.net[i]); }
                }
            }
        }
        Step::SetReset { who } => {
            let p = w.peers[who];
            assert(w2.net == w.net);
            assert forall|i: int| 0 <= i < 2 implies xinv_p(d, n, w2, i) by {
                assert(w2.peers[i] == if i == who { Peer { needs_reset: true, ..p } } else { w.peers[i] });
                assert(w2.peers[1 - i] == if 1 - i == who { Peer { needs_reset: true, ..p } } else { w.peers[1 - i] });
            }
        }
        Step::Timeout { who } => {
            let p = w.peers[who];
            assert(w2.net == w.net);
            assert forall|i: int| 0 <= i < 2 implies xinv_p(d, n, w2, i) by {
                assert(w2.peers[i] == if i == who { tmo(p) } else { w.peers[i] });
                assert(w2.peers[1 - i] == if 1 - i == who { tmo(p) } else { w.peers[1 - i] });
            }
        }
    }
}

pub proof fn theorem_sinv_reachable(d: Deps, n: int, w: World, k: nat)
    requires wf(d, n), reachable(d, n, w, k), ensures sinv(d, n, w),
    decreases k,
{
    if k == 0 { lemma_init(d, n, w); lemma_xinit(d, n, w); } else {
        reveal_with_fuel(reachable, 2);
        assert(reachable(d, n, w, k) == (exists|w0: World, st: Step| reachable(d, n, w0, (k - 1) as nat) && next(d, n, w0, st, w)));
        assert(exists|w0: World, st: Step| #[trigger] reachable(d, n, w0, (k - 1) as nat) && #[trigger] next(d, n, w0, st, w));
        let (w0, st) = choose|w0: World, st: Step| #[trigger] reachable(d, n, w0, (k - 1) as nat) && #[trigger] next(d, n, w0, st, w);
        theorem_sinv_reachable(d, n, w0, (k - 1) as nat);
        lemma_step(d, n, w0, st, w);
        lemma_xstep(d, n, w0, st, w);
    }
}

// =====================================================================================
// Part 3: counting measure and step monotonicity (no edits)
// =====================================================================================
pub open spec fn cnt(s: ISet<int>, k: nat) -> nat decreases k {
    if k == 0 { 0 } else { cnt(s, (k - 1) as nat) + (if s.contains((k - 1) as int) { 1nat } else { 0nat }) }
}
proof fn cnt_mono(s: ISet<int>, t: ISet<int>, k: nat)
    requires s.subset_of(t), ensures cnt(s, k) <= cnt(t, k), decreases k,
{ if k > 0 { cnt_mono(s, t, (k - 1) as nat); } }
proof fn cnt_eq(s: ISet<int>, t: ISet<int>, k: nat)
    requires s.subset_of(t), cnt(s, k) == cnt(t, k),
    ensures forall|c: int| 0 <= c < k && t.contains(c) ==> s.contains(c), decreases k,
{
    if k > 0 {
        cnt_mono(s, t, (k - 1) as nat);
        cnt_eq(s, t, (k - 1) as nat);
        assert(s.contains((k - 1) as int) == t.contains((k - 1) as int));
    }
}

pub open spec fn gset(w: World, a: int) -> ISet<int> { w.peers[1 - a].doc.difference(w.peers[a].doc) }
pub open spec fn rset(w: World, a: int) -> ISet<int> { w.peers[1 - a].doc.difference(w.peers[a].doc.union(w.peers[a].queue)) }
pub open spec fn phi(n: int, w: World) -> nat {
    cnt(gset(w, 0), n as nat) + cnt(gset(w, 1), n as nat) + cnt(rset(w, 0), n as nat) + cnt(rset(w, 1), n as nat)
}
pub open spec fn rel_i(w: World, w2: World, i: int) -> bool {
    w.peers[i].doc.subset_of(w2.peers[i].doc)
    && w2.peers[i].doc.subset_of(w.peers[i].doc.union(w.peers[1 - i].doc))
    && gset(w2, i).subset_of(gset(w, i)) && rset(w2, i).subset_of(rset(w, i))
}
pub open spec fn rel(w: World, w2: World) -> bool { rel_i(w, w2, 0) && rel_i(w, w2, 1) }

pub proof fn lemma_rel_trans(w: World, w1: World, w2: World)
    requires w.peers.len() == 2, w1.peers.len() == 2, w2.peers.len() == 2, rel(w, w1), rel(w1, w2), ensures rel(w, w2),
{
    assert forall|i: int| 0 <= i < 2 implies rel_i(w, w2, i) by {
        assert(rel_i(w, w1, i) && rel_i(w1, w2, i) && rel_i(w, w1, 1 - i) && rel_i(w1, w2, 1 - i));
        assert forall|x: int| w.peers[i].doc.contains(x) implies w2.peers[i].doc.contains(x) by {
            assert(w1.peers[i].doc.contains(x));
        }
        assert forall|x: int| w2.peers[i].doc.contains(x) implies w.peers[i].doc.union(w.peers[1 - i].doc).contains(x) by {
            if !w1.peers[i].doc.contains(x) { assert(w1.peers[1 - i].doc.contains(x)); }
        }
        assert forall|x: int| gset(w2, i).contains(x) implies gset(w, i).contains(x) by { assert(gset(w1, i).contains(x)); }
        assert forall|x: int| rset(w2, i).contains(x) implies rset(w, i).contains(x) by { assert(rset(w1, i).contains(x)); }
    }
}
pub proof fn lemma_rel_refl(w: World)
    requires w.peers.len() == 2, ensures rel(w, w),
{
    assert forall|i: int| 0 <= i < 2 implies rel_i(w, w, i) by {
        assert forall|x: int| w.peers[i].doc.contains(x) implies w.peers[i].doc.union(w.peers[1 - i].doc).contains(x) by {}
    }
}
pub proof fn lemma_phi_le(n: int, w: World, w2: World)
    requires n >= 0, w.peers.len() == 2, w2.peers.len() == 2, rel(w, w2), ensures phi(n, w2) <= phi(n, w),
{
    cnt_mono(gset(w2, 0), gset(w, 0), n as nat); cnt_mono(gset(w2, 1), gset(w, 1), n as nat);
    cnt_mono(rset(w2, 0), rset(w, 0), n as nat); cnt_mono(rset(w2, 1), rset(w, 1), n as nat);
}

pub open spec fn passive_step(st: Step) -> bool { match st { Step::Edit { .. } => false, _ => true } }

pub proof fn lemma_rel_step(d: Deps, n: int, w: World, st: Step, w2: World)
    requires wf(d, n), inv(d, n, w), xinv(d, n, w), next(d, n, w, st, w2), passive_step(st), ensures rel(w, w2),
{
    lemma_xstep(d, n, w, st, w2);
    lemma_step(d, n, w, st, w2);
    assert(w2.peers.len() == 2);
    match st {
        Step::Recv { who, m, s2, keep } => {
            let p = w.peers[who];
            let q = 1 - who;
            let p2 = recv(d, n, p, m, s2);
            let pool = p.queue.union(m.changes);
            assert(w.net[q].contains(m));
            assert(pool.subset_of(w.peers[q].doc.union(p.doc))) by {
                assert forall|x: int| pool.contains(x) implies w.peers[q].doc.union(p.doc).contains(x) by {
                    if p.queue.contains(x) { assert(p.queue.subset_of(w.peers[q].doc)); }
                }
            }
            assert(w2.peers[who] == p2 && w2.peers[q] == w.peers[q]);
            assert forall|i: int| 0 <= i < 2 implies rel_i(w, w2, i) by {
                if i == who {
                    assert(p.doc.subset_of(s2) && s2.subset_of(p.doc.union(pool)));
                    assert forall|x: int| s2.contains(x) implies p.doc.union(w.peers[q].doc).contains(x) by {
                        if !p.doc.contains(x) { assert(pool.contains(x)); }
                    }
                    assert forall|x: int| gset(w2, i).contains(x) implies gset(w, i).contains(x) by {}
                    assert forall|x: int| rset(w2, i).contains(x) implies rset(w, i).contains(x) by {
                        assert(!p2.doc.contains(x) && !p2.queue.contains(x));
                        if p.queue.contains(x) { assert(pool.contains(x)); assert(s2.contains(x) || p2.queue.contains(x)); }
                    }
                } else {
                    assert forall|x: int| gset(w2, i).contains(x) implies gset(w, i).contains(x) by {
                        if !p.doc.contains(x) { assert(pool.contains(x)); }
                    }
                    assert forall|x: int| rset(w2, i).contains(x) implies rset(w, i).contains(x) by {
                        if !p.doc.contains(x) { assert(pool.contains(x)); }
                    }
                    assert forall|x: int| w.peers[i].doc.contains(x) implies w.peers[i].doc.union(w.peers[1 - i].doc).contains(x) by {}
                }
            }
        }
        Step::Gen { who, bloom, fake } => {
            let p = w.peers[who];
            lemma_gen_props(d, n, p, bloom, fake);
            let r = gen(d, n, p, bloom, fake);
            assert(w2.peers[who] == r.0);
            assert forall|i: int| 0 <= i < 2 implies rel_i(w, w2, i) by {
                assert(w2.peers[i].doc == w.peers[i].doc && w2.peers[i].queue == w.peers[i].queue);
                assert(w2.peers[1 - i].doc == w.peers[1 - i].doc && w2.peers[1 - i].queue == w.peers[1 - i].queue);
                assert forall|x: int| w.peers[i].doc.contains(x) implies w.peers[i].doc.union(w.peers[1 - i].doc).contains(x) by {}
                assert(gset(w2, i) == gset(w, i) && rset(w2, i) == rset(w, i));
                assert(gset(w2, i).subset_of(gset(w, i)) && rset(w2, i).subset_of(rset(w, i)));
            }
        }
        Step::Timeout { who } => {
            assert forall|i: int| 0 <= i < 2 implies rel_i(w, w2, i) by {
                assert(w2.peers[i].doc == w.peers[i].doc && w2.peers[i].queue == w.peers[i].queue);
                assert(w2.peers[1 - i].doc == w.peers[1 - i].doc && w2.peers[1 - i].queue == w.peers[1 - i].queue);
                assert forall|x: int| w.peers[i].doc.contains(x) implies w.peers[i].doc.union(w.peers[1 - i].doc).contains(x) by {}
                assert(gset(w2, i) == gset(w, i) && rset(w2, i) == rset(w, i));
                assert(gset(w2, i).subset_of(gset(w, i)) && rset(w2, i).subset_of(rset(w, i)));
            }
        }
        _ => {
            assert forall|i: int| 0 <= i < 2 implies rel_i(w, w2, i) by {
                assert(w2.peers[i].doc == w.peers[i].doc && w2.peers[i].queue == w.peers[i].queue);
                assert(w2.peers[1 - i].doc == w.peers[1 - i].doc && w2.peers[1 - i].queue == w.peers[1 - i].queue);
                assert forall|x: int| w.peers[i].doc.contains(x) implies w.peers[i].doc.union(w.peers[1 - i].doc).contains(x) by {}
                assert(gset(w2, i) == gset(w, i) && rset(w2, i) == rset(w, i));
                assert(gset(w2, i).subset_of(gset(w, i)) && rset(w2, i).subset_of(rset(w, i)));
            }
        }
    }
}

// =====================================================================================
// Part 4: lock-step rounds (a particular scheduler of the model; every round is 4-6 model steps)
//   Timeout A; Timeout B; Gen A; Gen B; then each generated message is either dropped (loss) or received.
// =====================================================================================
pub struct RP {
    pub ba: ISet<int>, pub fa: bool, pub bb: ISet<int>, pub fb: bool,
    pub s2a: ISet<int>, pub s2b: ISet<int>, pub lossa: bool, pub lossb: bool,
}
pub open spec fn rw1(d: Deps, n: int, w: World) -> World { apply(d, n, w, Step::Timeout { who: 0 }) }
pub open spec fn rw2(d: Deps, n: int, w: World) -> World { apply(d, n, rw1(d, n, w), Step::Timeout { who: 1 }) }
pub open spec fn rw3(d: Deps, n: int, w: World, rp: RP) -> World { apply(d, n, rw2(d, n, w), Step::Gen { who: 0, bloom: rp.ba, fake: rp.fa }) }
pub open spec fn rw4(d: Deps, n: int, w: World, rp: RP) -> World { apply(d, n, rw3(d, n, w, rp), Step::Gen { who: 1, bloom: rp.bb, fake: rp.fb }) }
pub open spec fn msg_a(d: Deps, n: int, w: World, rp: RP) -> Option<Msg> { gen(d, n, rw2(d, n, w).peers[0], rp.ba, rp.fa).1 }
pub open spec fn msg_b(d: Deps, n: int, w: World, rp: RP) -> Option<Msg> { gen(d, n, rw3(d, n, w, rp).peers[1], rp.bb, rp.fb).1 }
pub open spec fn st5(rp: RP, m: Msg) -> Step {
    if rp.lossa { Step::Drop { who: 0, m } } else { Step::Recv { who: 1, m, s2: rp.s2b, keep: false } }
}
pub open spec fn st6(rp: RP, m: Msg) -> Step {
    if rp.lossb { Step::Drop { who: 1, m } } else { Step::Recv { who: 0, m, s2: rp.s2a, keep: false } }
}
pub open spec fn rw5(d: Deps, n: int, w: World, rp: RP) -> World {
    match msg_a(d, n, w, rp) { Some(m) => apply(d, n, rw4(d, n, w, rp), st5(rp, m)), None => rw4(d, n, w, rp) }
}
pub open spec fn rw6(d: Deps, n: int, w: World, rp: RP) -> World {
    match msg_b(d, n, w, rp) { Some(m) => apply(d, n, rw5(d, n, w, rp), st6(rp, m)), None => rw5(d, n, w, rp) }
}
pub open spec fn rvalid(d: Deps, n: int, w: World, rp: RP) -> bool {
    guard(d, n, w, Step::Timeout { who: 0 })
    && guard(d, n, rw1(d, n, w), Step::Timeout { who: 1 })
    && guard(d, n, rw2(d, n, w), Step::Gen { who: 0, bloom: rp.ba, fake: rp.fa })
    && guard(d, n, rw3(d, n, w, rp), Step::Gen { who: 1, bloom: rp.bb, fake: rp.fb })
    && (match msg_a(d, n, w, rp) { Some(m) => guard(d, n, rw4(d, n, w, rp), st5(rp, m)), None => true })
    && (match msg_b(d, n, w, rp) { Some(m) => guard(d, n, rw5(d, n, w, rp), st6(rp, m)), None => true })
}
pub open spec fn good(rp: RP) -> bool { !rp.lossa && !rp.lossb }

proof fn lemma_one(d: Deps, n: int, w: World, st: Step, w2: World)
    requires wf(d, n), sinv(d, n, w), next(d, n, w, st, w2), passive_step(st), ensures sinv(d, n, w2), rel(w, w2),
{
    lemma_step(d, n, w, st, w2); lemma_xstep(d, n, w, st, w2); lemma_rel_step(d, n, w, st, w2);
}

pub proof fn lemma_round(d: Deps, n: int, w: World, rp: RP)
    requires wf(d, n), sinv(d, n, w), rvalid(d, n, w, rp),
    ensures sinv(d, n, rw6(d, n, w, rp)), rel(w, rw6(d, n, w, rp)),
{
    let w1 = rw1(d, n, w); let w2 = rw2(d, n, w); let w3 = rw3(d, n, w, rp); let w4 = rw4(d, n, w, rp);
    let w5 = rw5(d, n, w, rp); let w6 = rw6(d, n, w, rp);
    lemma_one(d, n, w, Step::Timeout { who: 0 }, w1);
    lemma_one(d, n, w1, Step::Timeout { who: 1 }, w2);
    lemma_one(d, n, w2, Step::Gen { who: 0, bloom: rp.ba, fake: rp.fa }, w3);
    lemma_one(d, n, w3, Step::Gen { who: 1, bloom: rp.bb, fake: rp.fb }, w4);
    lemma_rel_trans(w, w1, w2); lemma_rel_trans(w, w2, w3); lemma_rel_trans(w, w3, w4);
    match msg_a(d, n, w, rp) {
        Some(m) => { lemma_one(d, n, w4, st5(rp, m), w5); lemma_rel_trans(w, w4, w5); }
        None => { lemma_rel_refl(w4); lemma_rel_trans(w, w4, w5); }
    }
    match msg_b(d, n, w, rp) {
        Some(m) => { lemma_one(d, n, w5, st6(rp, m), w6); lemma_rel_trans(w, w5, w6); }
        None => { lemma_rel_refl(w5); lemma_rel_trans(w, w5, w6); }
    }
}

// peer-level view of a round
pub open spec fn tga(d: Deps, n: int, w: World, rp: RP) -> (Peer, Option<Msg>) { gen(d, n, tmo(w.peers[0]), rp.ba, rp.fa) }
pub open spec fn tgb(d: Deps, n: int, w: World, rp: RP) -> (Peer, Option<Msg>) { gen(d, n, tmo(w.peers[1]), rp.bb, rp.fb) }
pub open spec fn fin_b(d: Deps, n: int, w: World, rp: RP) -> Peer {
    match tga(d, n, w, rp).1 {
        Some(m) => if rp.lossa { tgb(d, n, w, rp).0 } else { recv(d, n, tgb(d, n, w, rp).0, m, rp.s2b) },
        None => tgb(d, n, w, rp).0,
    }
}
pub open spec fn fin_a(d: Deps, n: int, w: World, rp: RP) -> Peer {
    match tgb(d, n, w, rp).1 {
        Some(m) => if rp.lossb { tga(d, n, w, rp).0 } else { recv(d, n, tga(d, n, w, rp).0, m, rp.s2a) },
        None => tga(d, n, w, rp).0,
    }
}
pub proof fn lemma_round_peers(d: Deps, n: int, w: World, rp: RP)
    requires wf(d, n), sinv(d, n, w), rvalid(d, n, w, rp),
    ensures rw6(d, n, w, rp).peers.len() == 2, rw6(d, n, w, rp).peers[0] == fin_a(d, n, w, rp), rw6(d, n, w, rp).peers[1] == fin_b(d, n, w, rp),
{
    let w1 = rw1(d, n, w); let w2 = rw2(d, n, w); let w3 = rw3(d, n, w, rp); let w4 = rw4(d, n, w, rp);
    let w5 = rw5(d, n, w, rp); let w6 = rw6(d, n, w, rp);
    assert(w.peers.len() == 2);
    assert(w1.peers == w.peers.update(0, tmo(w.peers[0])));
    assert(w2.peers == w1.peers.update(1, tmo(w.peers[1])));
    assert(w2.peers[0] == tmo(w.peers[0]) && w2.peers[1] == tmo(w.peers[1]));
    assert(w2.net == w.net);
    let ga = tga(d, n, w, rp);
    assert(w3.peers == w2.peers.update(0, ga.0));
    assert(w3.peers[1] == tmo(w.peers[1]));
    let gb = tgb(d, n, w, rp);
    assert(w4.peers == w3.peers.update(1, gb.0));
    assert(w4.peers[0] == ga.0 && w4.peers[1] == gb.0 && w4.peers.len() == 2);
    match msg_a(d, n, w, rp) {
        Some(m) => {
            if rp.lossa { assert(w5.peers == w4.peers); }
            else { assert(w5.peers == w4.peers.update(1, recv(d, n, w4.peers[1], m, rp.s2b))); }
        }
        None => {}
    }
    assert(w5.peers.len() == 2);
    assert(w5.peers[0] == ga.0);
    match msg_b(d, n, w, rp) {
        Some(m) => {
            if rp.lossb { assert(w6.peers == w5.peers); }
            else { assert(w6.peers == w5.peers.update(0, recv(d, n, w5.peers[0], m, rp.s2a))); }
        }
        None => {}
    }
}

// =====================================================================================
// Part 5: one round, facts about the sender's message and the receiver's resulting state
// =====================================================================================
proof fn lemma_head_out(d: Deps, n: int, sb: ISet<int>, sa: ISet<int>, c: int)
    requires wf(d, n), closed(d, sa), bounded(sb, n), sb.contains(c), !sa.contains(c),
    ensures exists|h: int| heads(d, sb).contains(h) && !sa.contains(h),
    decreases n - c,
{
    if !heads(d, sb).contains(c) {
        let c2 = choose|c2: int| sb.contains(c2) && #[trigger] d(c2).contains(c);
        assert(!sa.contains(c2)) by { if sa.contains(c2) { assert(sa.contains(c)); } }
        assert(c < c2);
        lemma_head_out(d, n, sb, sa, c2);
    }
}
proof fn lemma_heads_ne(d: Deps, n: int, sa: ISet<int>, sb: ISet<int>)
    requires wf(d, n), closed(d, sa), closed(d, sb), bounded(sa, n), bounded(sb, n), !sb.subset_of(sa),
    ensures heads(d, sb) != heads(d, sa),
{
    if heads(d, sb) == heads(d, sa) {
        lemma_heads_determine(d, n, sa, sb);
        assert(sb.subset_of(sa));
    }
}
proof fn lemma_not_known(d: Deps, n: int, w: World, a: int)
    requires wf(d, n), sinv(d, n, w), 0 <= a < 2, !w.peers[1 - a].doc.subset_of(w.peers[a].doc),
    ensures w.peers[1 - a].their_heads != Some(heads(d, w.peers[1 - a].doc)),
{
    let b = 1 - a;
    assert(peer_inv(d, n, w, b));
    if w.peers[b].their_heads == Some(heads(d, w.peers[b].doc)) {
        let t = choose|t: ISet<int>| closed(d, t) && bounded(t, n) && t.subset_of(w.peers[a].doc) && heads(d, t) == heads(d, w.peers[b].doc);
        lemma_heads_determine(d, n, w.peers[b].doc, t);
        assert(w.peers[b].doc.subset_of(w.peers[a].doc));
    }
}
proof fn lemma_no_reset(d: Deps, n: int, w: World, i: int)
    requires sinv(d, n, w), 0 <= i < 2, ensures !must_reset(w.peers[i]),
{
    assert(xinv_p(d, n, w, i));
    match w.peers[i].their_have {
        Some(h) => { if h.len() > 0 { assert(h[0].last_sync.subset_of(w.peers[i].doc)); } }
        None => {}
    }
}
proof fn lemma_gen_ns(d: Deps, n: int, p: Peer, bloom: ISet<int>, fake: bool)
    requires !must_reset(p), !p.in_flight, p.their_heads != Some(heads(d, p.doc)),
    ensures
        gen(d, n, p, bloom, fake).1 is Some,
        ({ let m = gen(d, n, p, bloom, fake).1.unwrap();
           m.heads == (if p.needs_reset && fake { ISet::<int>::empty() } else { heads(d, p.doc) })
           && m.need == missing(d, n, p.doc, p.queue, opt_set(p.their_heads))
           && send_set(d, n, p).subset_of(m.changes) }),
        gen(d, n, p, bloom, fake).0.needs_reset == false,
        gen(d, n, p, bloom, fake).0.their_heads == p.their_heads,
{ lemma_sends(d, n, p, bloom); }

// ---- walk / missing
proof fn lemma_walk_notin(d: Deps, s: ISet<int>, q: ISet<int>, st: ISet<int>, k: nat, x: int)
    requires walk(d, s, q, st, k).contains(x), ensures !s.contains(x), decreases k,
{
    if k > 0 {
        if walk(d, s, q, st, (k - 1) as nat).contains(x) { lemma_walk_notin(d, s, q, st, (k - 1) as nat, x); }
    }
}
proof fn lemma_walk_sub(d: Deps, s: ISet<int>, q: ISet<int>, st: ISet<int>, t: ISet<int>, k: nat)
    requires closed(d, t), st.subset_of(t), ensures walk(d, s, q, st, k).subset_of(t), decreases k,
{
    if k > 0 {
        lemma_walk_sub(d, s, q, st, t, (k - 1) as nat);
        let r = walk(d, s, q, st, (k - 1) as nat);
        assert forall|x: int| walk(d, s, q, st, k).contains(x) implies t.contains(x) by {
            if !r.contains(x) {
                let y = choose|y: int| r.contains(y) && q.contains(y) && #[trigger] d(y).contains(x) && !s.contains(x);
                assert(t.contains(y));
            }
        }
    }
}
proof fn lemma_walk_mono(d: Deps, s: ISet<int>, q: ISet<int>, st: ISet<int>, k1: nat, k2: nat)
    requires k1 <= k2, ensures walk(d, s, q, st, k1).subset_of(walk(d, s, q, st, k2)), decreases k2,
{
    if k1 < k2 {
        lemma_walk_mono(d, s, q, st, k1, (k2 - 1) as nat);
        let r = walk(d, s, q, st, (k2 - 1) as nat);
        assert forall|x: int| walk(d, s, q, st, k1).contains(x) implies walk(d, s, q, st, k2).contains(x) by {
            assert(r.contains(x));
        }
    }
}
proof fn lemma_chain(d: Deps, n: int, s: ISet<int>, q: ISet<int>, st: ISet<int>, y: int, k: nat)
    requires wf(d, n), 0 <= y, walk(d, s, q, st, k).contains(y), k + y + 1 <= n,
        forall|c: int| #[trigger] q.contains(c) ==> !d(c).subset_of(s),
    ensures exists|x: int| walk(d, s, q, st, n as nat).contains(x) && !q.contains(x),
    decreases y,
{
    if !q.contains(y) {
        lemma_walk_mono(d, s, q, st, k, n as nat);
        assert(walk(d, s, q, st, n as nat).contains(y));
    } else {
        assert(!d(y).subset_of(s));
        let z = choose|z: int| d(y).contains(z) && !s.contains(z);
        assert(0 <= z && z < y);
        let r = walk(d, s, q, st, k);
        assert(walk(d, s, q, st, (k + 1) as nat).contains(z)) by { assert(r.contains(y) && q.contains(y) && d(y).contains(z) && !s.contains(z)); }
        lemma_chain(d, n, s, q, st, z, (k + 1) as nat);
    }
}
proof fn lemma_exists_missing(d: Deps, n: int, sa: ISet<int>, qa: ISet<int>, sb: ISet<int>)
    requires wf(d, n), closed(d, sa), closed(d, sb), bounded(sb, n), !sb.subset_of(sa),
        forall|c: int| #[trigger] qa.contains(c) ==> !d(c).subset_of(sa),
    ensures exists|x: int| missing(d, n, sa, qa, heads(d, sb)).contains(x) && sb.contains(x) && !sa.contains(x) && !qa.contains(x),
{
    let c = choose|c: int| sb.contains(c) && !sa.contains(c);
    lemma_head_out(d, n, sb, sa, c);
    let h = choose|h: int| heads(d, sb).contains(h) && !sa.contains(h);
    assert(sb.contains(h));
    assert(walk(d, sa, qa, heads(d, sb), 0).contains(h));
    lemma_chain(d, n, sa, qa, heads(d, sb), h, 0);
    let x = choose|x: int| walk(d, sa, qa, heads(d, sb), n as nat).contains(x) && !qa.contains(x);
    lemma_walk_sub(d, sa, qa, heads(d, sb), sb, n as nat);
    lemma_walk_notin(d, sa, qa, heads(d, sb), n as nat, x);
    assert(heads(d, sb).subset_of(sb));
}

// ---- round facts
pub open spec fn tg(d: Deps, n: int, w: World, rp: RP, c: int) -> (Peer, Option<Msg>) { if c == 0 { tga(d, n, w, rp) } else { tgb(d, n, w, rp) } }
pub open spec fn fin(d: Deps, n: int, w: World, rp: RP, c: int) -> Peer { if c == 0 { fin_a(d, n, w, rp) } else { fin_b(d, n, w, rp) } }
pub open spec fn flag(rp: RP, c: int) -> bool { if c == 0 { rp.fa } else { rp.fb } }

proof fn lemma_rw4(d: Deps, n: int, w: World, rp: RP)
    requires wf(d, n), sinv(d, n, w),
    ensures rw4(d, n, w, rp).peers.len() == 2, rw4(d, n, w, rp).peers[0] == tga(d, n, w, rp).0, rw4(d, n, w, rp).peers[1] == tgb(d, n, w, rp).0,
{
    let w1 = rw1(d, n, w); let w2 = rw2(d, n, w); let w3 = rw3(d, n, w, rp);
    assert(w2.peers[0] == tmo(w.peers[0]) && w2.peers[1] == tmo(w.peers[1]));
    assert(w3.peers == w2.peers.update(0, tga(d, n, w, rp).0));
    assert(w3.peers[1] == tmo(w.peers[1]));
}

pub proof fn lemma_msg_of(d: Deps, n: int, w: World, rp: RP, c: int)
    requires wf(d, n), sinv(d, n, w), rvalid(d, n, w, rp), good(rp), 0 <= c < 2,
        w.peers[c].their_heads != Some(heads(d, w.peers[c].doc)),
    ensures
        tg(d, n, w, rp, c).1 is Some,
        ({ let m = tg(d, n, w, rp, c).1.unwrap();
           let pc = w.peers[c];
           let fo = fin(d, n, w, rp, 1 - c);
           m.heads == (if pc.needs_reset && flag(rp, c) { ISet::<int>::empty() } else { heads(d, pc.doc) })
           && m.need == missing(d, n, pc.doc, pc.queue, opt_set(pc.their_heads))
           && send_set(d, n, tmo(pc)).subset_of(m.changes)
           && fo.their_heads == Some(m.heads) && fo.their_need == Some(m.need) && fo.their_have == Some(m.have)
           && (forall|x: int| m.changes.contains(x) ==> fo.doc.contains(x) || fo.queue.contains(x)) }),
        fin(d, n, w, rp, c).needs_reset == false,
{
    lemma_no_reset(d, n, w, c);
    let pc = w.peers[c];
    let t = tmo(pc);
    assert(!must_reset(t));
    lemma_gen_ns(d, n, t, if c == 0 { rp.ba } else { rp.bb }, flag(rp, c));
    lemma_gen_props(d, n, t, if c == 0 { rp.ba } else { rp.bb }, flag(rp, c));
    lemma_rw4(d, n, w, rp);
    let g = tg(d, n, w, rp, c);
    let m = g.1.unwrap();
    let o = 1 - c;
    assert(w.peers.len() == 2);
    // the receiver's drain guard
    if c == 0 {
        assert(msg_a(d, n, w, rp) == g.1);
        assert(rw5(d, n, w, rp).peers.len() == 2 || true);
        assert(guard(d, n, rw4(d, n, w, rp), st5(rp, m)));
        let go = tgb(d, n, w, rp).0;
        assert(go.doc == w.peers[1].doc && go.queue == w.peers[1].queue);
        assert(drain_ok(d, go.doc, go.queue.union(m.changes), rp.s2b));
        let r = recv(d, n, go, m, rp.s2b);
        assert(fin_b(d, n, w, rp) == r);
        assert forall|x: int| m.changes.contains(x) implies r.doc.contains(x) || r.queue.contains(x) by {
            assert(go.queue.union(m.changes).contains(x));
        }
    } else {
        assert(msg_b(d, n, w, rp) == g.1);
        assert(guard(d, n, rw5(d, n, w, rp), st6(rp, m)));
        let go = tga(d, n, w, rp).0;
        // rw5 peer 0 is go (peer 0 untouched by a message to peer 1)
        let w4 = rw4(d, n, w, rp);
        let w5 = rw5(d, n, w, rp);
        match msg_a(d, n, w, rp) {
            Some(m0) => {
                if rp.lossa { assert(w5.peers == w4.peers); }
                else { assert(w5.peers == w4.peers.update(1, recv(d, n, w4.peers[1], m0, rp.s2b))); }
            }
            None => {}
        }
        assert(w5.peers[0] == go);
        assert(go.doc == w.peers[0].doc && go.queue == w.peers[0].queue);
        assert(drain_ok(d, go.doc, go.queue.union(m.changes), rp.s2a));
        let r = recv(d, n, go, m, rp.s2a);
        assert(fin_a(d, n, w, rp) == r);
        assert forall|x: int| m.changes.contains(x) implies r.doc.contains(x) || r.queue.contains(x) by {
            assert(go.queue.union(m.changes).contains(x));
        }
    }
}

// =====================================================================================
// Part 6: four good rounds strictly decrease phi unless the docs are equal
// =====================================================================================
proof fn lemma_const(d: Deps, n: int, w: World, w2: World)
    requires wf(d, n), sinv(d, n, w), sinv(d, n, w2), rel(w, w2), phi(n, w2) == phi(n, w),
    ensures forall|i: int| 0 <= i < 2 ==> (w2.peers[i].doc == w.peers[i].doc && w2.peers[i].queue == w.peers[i].queue
        && gset(w2, i) == gset(w, i) && rset(w2, i) == rset(w, i)),
{
    cnt_mono(gset(w2, 0), gset(w, 0), n as nat); cnt_mono(gset(w2, 1), gset(w, 1), n as nat);
    cnt_mono(rset(w2, 0), rset(w, 0), n as nat); cnt_mono(rset(w2, 1), rset(w, 1), n as nat);
    assert(inv(d, n, w) && inv(d, n, w2));
    assert forall|i: int| 0 <= i < 2 implies (w2.peers[i].doc == w.peers[i].doc
        && gset(w2, i) == gset(w, i) && rset(w2, i) == rset(w, i)) by {
        assert(peer_inv(d, n, w, 0) && peer_inv(d, n, w, 1) && peer_inv(d, n, w2, 0) && peer_inv(d, n, w2, 1));
        assert(rel_i(w, w2, i));
        cnt_eq(gset(w2, i), gset(w, i), n as nat);
        cnt_eq(rset(w2, i), rset(w, i), n as nat);
        assert(gset(w2, i) =~= gset(w, i)) by {
            assert forall|x: int| gset(w, i).contains(x) implies gset(w2, i).contains(x) by {
                assert(w.peers[1 - i].doc.contains(x));
                assert(bounded(w.peers[1 - i].doc, n));
            }
        }
        assert(rset(w2, i) =~= rset(w, i)) by {
            assert forall|x: int| rset(w, i).contains(x) implies rset(w2, i).contains(x) by {
                assert(w.peers[1 - i].doc.contains(x));
                assert(bounded(w.peers[1 - i].doc, n));
            }
        }
        // docs: elements gained by doc_i would leave gset
        assert forall|x: int| w2.peers[i].doc.contains(x) implies w.peers[i].doc.contains(x) by {
            if !w.peers[i].doc.contains(x) {
                assert(w.peers[1 - i].doc.contains(x));
                assert(gset(w, i).contains(x));
                assert(gset(w2, i).contains(x));
            }
        }
        assert(w2.peers[i].doc =~= w.peers[i].doc);
    }
    assert forall|i: int| 0 <= i < 2 implies w2.peers[i].queue == w.peers[i].queue by {
        assert(xinv_p(d, n, w, i) && xinv_p(d, n, w2, i));
        assert(w2.peers[i].doc == w.peers[i].doc && w2.peers[1 - i].doc == w.peers[1 - i].doc);
        assert(w2.peers[i].queue =~= w.peers[i].queue) by {
            assert forall|x: int| w2.peers[i].queue.contains(x) implies w.peers[i].queue.contains(x) by {
                assert(w2.peers[1 - i].doc.contains(x) && !w2.peers[i].doc.contains(x));
                assert(gset(w, i).contains(x));
                assert(!rset(w2, i).contains(x));
                assert(!rset(w, i).contains(x));
            }
            assert forall|x: int| w.peers[i].queue.contains(x) implies w2.peers[i].queue.contains(x) by {
                assert(w.peers[1 - i].doc.contains(x) && !w.peers[i].doc.contains(x));
                assert(gset(w2, i).contains(x));
                assert(!rset(w, i).contains(x));
                assert(!rset(w2, i).contains(x));
            }
        }
    }
}

proof fn lemma_send_has_need(d: Deps, n: int, s: ISet<int>, have: Seq<Have>, need: ISet<int>, x: int)
    requires need.contains(x), s.contains(x), ensures hashes_to_send(d, n, s, have, need).contains(x),
{}

proof fn lemma_peer_is_fin(d: Deps, n: int, w: World, rp: RP, c: int)
    requires wf(d, n), sinv(d, n, w), rvalid(d, n, w, rp), 0 <= c < 2,
    ensures rw6(d, n, w, rp).peers[c] == fin(d, n, w, rp, c),
{ lemma_round_peers(d, n, w, rp); }

pub open spec fn rnd_pre(d: Deps, n: int, w: World, rp: RP, a: int) -> bool {
    wf(d, n) && 0 <= a < 2 && sinv(d, n, w) && rvalid(d, n, w, rp) && good(rp)
    && !w.peers[1 - a].doc.subset_of(w.peers[a].doc)
}
proof fn lemma_s_flag(d: Deps, n: int, w: World, rp: RP, a: int)
    requires rnd_pre(d, n, w, rp, a), ensures rw6(d, n, w, rp).peers[1 - a].needs_reset == false,
{
    lemma_not_known(d, n, w, a);
    lemma_msg_of(d, n, w, rp, 1 - a);
    lemma_peer_is_fin(d, n, w, rp, 1 - a);
}
proof fn lemma_s_heads(d: Deps, n: int, w: World, rp: RP, a: int)
    requires rnd_pre(d, n, w, rp, a), w.peers[1 - a].needs_reset == false,
    ensures rw6(d, n, w, rp).peers[a].their_heads == Some(heads(d, w.peers[1 - a].doc)),
{
    lemma_not_known(d, n, w, a);
    lemma_msg_of(d, n, w, rp, 1 - a);
    lemma_peer_is_fin(d, n, w, rp, a);
}
proof fn lemma_s_need(d: Deps, n: int, w: World, rp: RP, a: int)
    requires rnd_pre(d, n, w, rp, a), w.peers[a].their_heads == Some(heads(d, w.peers[1 - a].doc)),
    ensures rw6(d, n, w, rp).peers[1 - a].their_need
        == Some(missing(d, n, w.peers[a].doc, w.peers[a].queue, heads(d, w.peers[1 - a].doc))),
        rw6(d, n, w, rp).peers[1 - a].their_have is Some,
{
    let b = 1 - a;
    assert(peer_inv(d, n, w, 0) && peer_inv(d, n, w, 1));
    lemma_heads_ne(d, n, w.peers[a].doc, w.peers[b].doc);
    lemma_msg_of(d, n, w, rp, a);
    lemma_peer_is_fin(d, n, w, rp, b);
}
proof fn lemma_s_send(d: Deps, n: int, w: World, rp: RP, a: int, x: int)
    requires rnd_pre(d, n, w, rp, a), w.peers[1 - a].doc.contains(x), w.peers[1 - a].their_have is Some,
        (match w.peers[1 - a].their_need { Some(nd) => nd.contains(x), None => false }),
    ensures rw6(d, n, w, rp).peers[a].doc.contains(x) || rw6(d, n, w, rp).peers[a].queue.contains(x),
{
    let b = 1 - a;
    lemma_not_known(d, n, w, a);
    lemma_msg_of(d, n, w, rp, b);
    lemma_peer_is_fin(d, n, w, rp, a);
    let pb = w.peers[b];
    let t = tmo(pb);
    match (pb.their_have, pb.their_need) {
        (Some(h), Some(nd)) => {
            lemma_send_has_need(d, n, pb.doc, h, nd, x);
            assert(send_set(d, n, t).contains(x));
        }
        _ => { assert(false); }
    }
}

pub proof fn lemma_window(d: Deps, n: int, w0: World, rp0: RP, rp1: RP, rp2: RP, rp3: RP, a: int)
    requires wf(d, n), 0 <= a < 2, sinv(d, n, w0),
        rvalid(d, n, w0, rp0), good(rp0),
        rvalid(d, n, rw6(d, n, w0, rp0), rp1), good(rp1),
        rvalid(d, n, rw6(d, n, rw6(d, n, w0, rp0), rp1), rp2), good(rp2),
        rvalid(d, n, rw6(d, n, rw6(d, n, rw6(d, n, w0, rp0), rp1), rp2), rp3), good(rp3),
        !w0.peers[1 - a].doc.subset_of(w0.peers[a].doc),
    ensures phi(n, rw6(d, n, rw6(d, n, rw6(d, n, rw6(d, n, w0, rp0), rp1), rp2), rp3)) < phi(n, w0),
{
    let b = 1 - a;
    let w1 = rw6(d, n, w0, rp0); let w2 = rw6(d, n, w1, rp1); let w3 = rw6(d, n, w2, rp2); let w4 = rw6(d, n, w3, rp3);
    lemma_round(d, n, w0, rp0); lemma_round(d, n, w1, rp1); lemma_round(d, n, w2, rp2); lemma_round(d, n, w3, rp3);
    assert(w0.peers.len() == 2 && w1.peers.len() == 2 && w2.peers.len() == 2 && w3.peers.len() == 2 && w4.peers.len() == 2);
    lemma_phi_le(n, w0, w1); lemma_phi_le(n, w1, w2); lemma_phi_le(n, w2, w3); lemma_phi_le(n, w3, w4);
    if phi(n, w4) >= phi(n, w0) {
        lemma_const(d, n, w0, w1); lemma_const(d, n, w1, w2); lemma_const(d, n, w2, w3); lemma_const(d, n, w3, w4);
        let da = w0.peers[a].doc; let db = w0.peers[b].doc; let qa = w0.peers[a].queue;
        assert(w1.peers[a].doc == da && w2.peers[a].doc == da && w3.peers[a].doc == da && w4.peers[a].doc == da);
        assert(w1.peers[b].doc == db && w2.peers[b].doc == db && w3.peers[b].doc == db && w4.peers[b].doc == db);
        assert(w1.peers[a].queue == qa && w2.peers[a].queue == qa && w3.peers[a].queue == qa);
        lemma_s_flag(d, n, w0, rp0, a);
        lemma_s_heads(d, n, w1, rp1, a);
        assert(inv(d, n, w2) && xinv(d, n, w2));
        assert(peer_inv(d, n, w0, 0) && peer_inv(d, n, w0, 1) && inv(d, n, w0));
        assert(peer_inv(d, n, w2, 0) && peer_inv(d, n, w2, 1));
        assert(xinv_p(d, n, w2, a));
        lemma_exists_missing(d, n, da, qa, db);
        let x = choose|x: int| missing(d, n, da, qa, heads(d, db)).contains(x) && db.contains(x) && !da.contains(x) && !qa.contains(x);
        lemma_s_need(d, n, w2, rp2, a);
        lemma_s_send(d, n, w3, rp3, a, x);
        assert(rset(w3, a).contains(x));
        assert(rset(w4, a) == rset(w3, a));
    }
}

// =====================================================================================
// Part 7: rounds are enabled (a drain always exists), so the liveness theorem is not vacuous
// =====================================================================================
pub open spec fn in_drain(d: Deps, s: ISet<int>, pool: ISet<int>, c: int) -> bool decreases (if c < 0 { 0int } else { c + 1 }) {
    if s.contains(c) { true } else if c < 0 || !pool.contains(c) { false } else {
        forall|x: int| #[trigger] d(c).contains(x) ==> (0 <= x && x < c && in_drain(d, s, pool, x))
    }
}
pub open spec fn drain_set(d: Deps, s: ISet<int>, pool: ISet<int>) -> ISet<int> { ISet::new(|c: int| in_drain(d, s, pool, c)) }

pub proof fn lemma_drain_exists(d: Deps, n: int, s: ISet<int>, pool: ISet<int>)
    requires wf(d, n), closed(d, s), bounded(s, n), bounded(pool, n),
    ensures drain_ok(d, s, pool, drain_set(d, s, pool)),
{
    let s2 = drain_set(d, s, pool);
    assert(s.subset_of(s2)) by { assert forall|c: int| s.contains(c) implies s2.contains(c) by { reveal_with_fuel(in_drain, 2); } }
    assert(s2.subset_of(s.union(pool))) by {
        assert forall|c: int| s2.contains(c) implies s.union(pool).contains(c) by { reveal_with_fuel(in_drain, 2); }
    }
    assert(closed(d, s2)) by {
        assert forall|c: int, x: int| s2.contains(c) && #[trigger] d(c).contains(x) implies s2.contains(x) by {
            reveal_with_fuel(in_drain, 2);
            if s.contains(c) { assert(s.contains(x)); }
        }
    }
    assert forall|c: int| pool.contains(c) && !s2.contains(c) implies !(d(c).subset_of(s2)) by {
        reveal_with_fuel(in_drain, 2);
        if d(c).subset_of(s2) {
            assert forall|x: int| #[trigger] d(c).contains(x) implies (0 <= x && x < c && in_drain(d, s, pool, x)) by {
                assert(s2.contains(x));
            }
            assert(in_drain(d, s, pool, c));
        }
    }
}

pub proof fn lemma_round_exists(d: Deps, n: int, w: World)
    requires wf(d, n), sinv(d, n, w),
    ensures exists|rp: RP| rvalid(d, n, w, rp) && good(rp),
{
    assert(inv(d, n, w) && xinv(d, n, w));
    assert(peer_inv(d, n, w, 0) && peer_inv(d, n, w, 1) && xinv_p(d, n, w, 0) && xinv_p(d, n, w, 1));
    let e = ISet::<int>::empty();
    let rp0 = RP { ba: w.peers[0].doc, fa: false, bb: w.peers[1].doc, fb: false, s2a: e, s2b: e, lossa: false, lossb: false };
    let w1 = rw1(d, n, w); let w2 = rw2(d, n, w); let w3 = rw3(d, n, w, rp0); let w4 = rw4(d, n, w, rp0);
    assert(w2.peers[0] == tmo(w.peers[0]) && w2.peers[1] == tmo(w.peers[1]) && w2.peers.len() == 2);
    lemma_gen_props(d, n, tmo(w.peers[0]), rp0.ba, rp0.fa);
    lemma_gen_props(d, n, tmo(w.peers[1]), rp0.bb, rp0.fb);
    lemma_rw4(d, n, w, rp0);
    let ga = tga(d, n, w, rp0); let gb = tgb(d, n, w, rp0);
    assert(w4.peers[0].doc == w.peers[0].doc && w4.peers[0].queue == w.peers[0].queue);
    assert(w4.peers[1].doc == w.peers[1].doc && w4.peers[1].queue == w.peers[1].queue);
    // s2 for B receiving A's message, s2 for A receiving B's message
    let s2b = match ga.1 {
        Some(m) => if m.changes == e { w.peers[1].doc } else { drain_set(d, w.peers[1].doc, w.peers[1].queue.union(m.changes)) },
        None => e };
    let s2a = match gb.1 {
        Some(m) => if m.changes == e { w.peers[0].doc } else { drain_set(d, w.peers[0].doc, w.peers[0].queue.union(m.changes)) },
        None => e };
    let rp = RP { s2a: s2a, s2b: s2b, ..rp0 };
    assert(rw3(d, n, w, rp) == w3 && rw4(d, n, w, rp) == w4);
    assert(msg_a(d, n, w, rp) == ga.1 && msg_b(d, n, w, rp) == gb.1);
    // recv guard facts
    match ga.1 {
        Some(m) => {
            assert(w4.net[0].contains(m)) by { assert(w4.net[0] == w3.net[0]); assert(w3.net[0] == w2.net[0].insert(m)); }
            let p = w.peers[1];
            assert(bounded(p.queue.union(m.changes), n)) by {
                assert forall|x: int| p.queue.union(m.changes).contains(x) implies 0 <= x && x < n by {
                    if !p.queue.contains(x) { assert(m.changes.subset_of(w.peers[0].doc.union(w.peers[0].queue))); assert(w.peers[0].doc.contains(x) || w.peers[0].queue.contains(x)); }
                }
            }
            if m.changes == e {
                assert(drain_ok(d, p.doc, p.queue.union(m.changes), p.doc)) by {
                    assert(p.queue.union(e) =~= p.queue);
                    assert forall|c: int| p.queue.contains(c) && !p.doc.contains(c) implies !(d(c).subset_of(p.doc)) by {}
                }
            } else { lemma_drain_exists(d, n, p.doc, p.queue.union(m.changes)); }
        }
        None => {}
    }
    let w5 = rw5(d, n, w, rp);
    match gb.1 {
        Some(m) => {
            let p = w.peers[0];
            match ga.1 {
                Some(m0) => { assert(w5.net[1] == w4.net[1]); }
                None => {}
            }
            assert(w4.net[1].contains(m)) by { assert(w4.net[1] == w3.net[1].insert(m)); }
            assert(w5.net[1].contains(m));
            assert(w5.peers.len() == 2);
            assert(w5.peers[0] == w4.peers[0]);
            assert(bounded(p.queue.union(m.changes), n)) by {
                assert forall|x: int| p.queue.union(m.changes).contains(x) implies 0 <= x && x < n by {
                    if !p.queue.contains(x) { assert(m.changes.subset_of(w.peers[1].doc.union(w.peers[1].queue))); assert(w.peers[1].doc.contains(x) || w.peers[1].queue.contains(x)); }
                }
            }
            if m.changes == e {
                assert(drain_ok(d, p.doc, p.queue.union(m.changes), p.doc)) by {
                    assert(p.queue.union(e) =~= p.queue);
                    assert forall|c: int| p.queue.contains(c) && !p.doc.contains(c) implies !(d(c).subset_of(p.doc)) by {}
                }
            } else { lemma_drain_exists(d, n, p.doc, p.queue.union(m.changes)); }
        }
        None => {}
    }
    assert(rvalid(d, n, w, rp) && good(rp));
}

// =====================================================================================
// Part 8: LIVENESS under fair-lossy rounds
//   A run is an infinite sequence of rounds starting from any reachable world (after the last local edit).
//   Fair-lossy (our formalization): for every m there are 4 consecutive loss-free rounds at some k >= m.
//   Conclusion: from some round on, the two docs are identical (and stay so).
// =====================================================================================
pub open spec fn run_ok(d: Deps, n: int, ws: spec_fn(nat) -> World, rps: spec_fn(nat) -> RP) -> bool {
    forall|k: nat| #![trigger rps(k)] rvalid(d, n, ws(k), rps(k)) && ws((k + 1) as nat) == rw6(d, n, ws(k), rps(k))
}
pub open spec fn win4(rps: spec_fn(nat) -> RP, m: nat) -> bool {
    exists|k: nat| #![trigger rps(k)] k >= m && good(rps(k)) && good(rps((k + 1) as nat))
        && good(rps((k + 2) as nat)) && good(rps((k + 3) as nat))
}
pub open spec fn fair_lossy(rps: spec_fn(nat) -> RP) -> bool { forall|m: nat| #[trigger] win4(rps, m) }

proof fn lemma_run_at(d: Deps, n: int, ws: spec_fn(nat) -> World, rps: spec_fn(nat) -> RP, k: nat)
    requires run_ok(d, n, ws, rps),
    ensures rvalid(d, n, ws(k), rps(k)), ws((k + 1) as nat) == rw6(d, n, ws(k), rps(k)),
{}
proof fn lemma_run_sinv(d: Deps, n: int, ws: spec_fn(nat) -> World, rps: spec_fn(nat) -> RP, k: nat)
    requires wf(d, n), sinv(d, n, ws(0)), run_ok(d, n, ws, rps), ensures sinv(d, n, ws(k)), decreases k,
{
    if k > 0 {
        lemma_run_sinv(d, n, ws, rps, (k - 1) as nat);
        lemma_run_at(d, n, ws, rps, (k - 1) as nat);
        lemma_round(d, n, ws((k - 1) as nat), rps((k - 1) as nat));
    }
}
proof fn lemma_run_mono(d: Deps, n: int, ws: spec_fn(nat) -> World, rps: spec_fn(nat) -> RP, i: nat, j: nat)
    requires wf(d, n), n >= 0, sinv(d, n, ws(0)), run_ok(d, n, ws, rps), i <= j,
    ensures phi(n, ws(j)) <= phi(n, ws(i)), decreases j - i,
{
    if i < j {
        lemma_run_mono(d, n, ws, rps, i, (j - 1) as nat);
        lemma_run_sinv(d, n, ws, rps, (j - 1) as nat);
        lemma_run_at(d, n, ws, rps, (j - 1) as nat);
        lemma_round(d, n, ws((j - 1) as nat), rps((j - 1) as nat));
        lemma_phi_le(n, ws((j - 1) as nat), ws(j));
    }
}
proof fn cnt_pos(s: ISet<int>, k: nat)
    requires cnt(s, k) > 0, ensures exists|c: int| 0 <= c < k && s.contains(c), decreases k,
{ if k > 0 { if cnt(s, (k - 1) as nat) > 0 { cnt_pos(s, (k - 1) as nat); } } }

// phi == 0 means identical docs
proof fn lemma_phi_zero(d: Deps, n: int, w: World)
    requires wf(d, n), sinv(d, n, w), phi(n, w) == 0, ensures w.peers[0].doc == w.peers[1].doc,
{
    assert(inv(d, n, w));
    assert(peer_inv(d, n, w, 0) && peer_inv(d, n, w, 1));
    assert(cnt(gset(w, 0), n as nat) == 0 && cnt(gset(w, 1), n as nat) == 0);
    assert forall|x: int| w.peers[1].doc.contains(x) implies w.peers[0].doc.contains(x) by {
        if !w.peers[0].doc.contains(x) { assert(gset(w, 0).contains(x)); cnt_mono(ISet::<int>::empty().insert(x), gset(w, 0), n as nat); lemma_cnt_single(x, n as nat); }
    }
    assert forall|x: int| w.peers[0].doc.contains(x) implies w.peers[1].doc.contains(x) by {
        if !w.peers[1].doc.contains(x) { assert(gset(w, 1).contains(x)); cnt_mono(ISet::<int>::empty().insert(x), gset(w, 1), n as nat); lemma_cnt_single(x, n as nat); }
    }
    assert(w.peers[0].doc =~= w.peers[1].doc);
}
proof fn lemma_cnt_single(x: int, k: nat)
    requires 0 <= x < k, ensures cnt(ISet::<int>::empty().insert(x), k) == 1, decreases k,
{
    let s = ISet::<int>::empty().insert(x);
    if k > 0 {
        if x < k - 1 { lemma_cnt_single(x, (k - 1) as nat); assert(!s.contains((k - 1) as int)); }
        else { lemma_cnt_zero_below(x, (k - 1) as nat); assert(s.contains((k - 1) as int)); }
    }
}
proof fn lemma_cnt_zero_below(x: int, k: nat)
    requires k <= x, ensures cnt(ISet::<int>::empty().insert(x), k) == 0, decreases k,
{ if k > 0 { lemma_cnt_zero_below(x, (k - 1) as nat); } }

proof fn lemma_live_from(d: Deps, n: int, ws: spec_fn(nat) -> World, rps: spec_fn(nat) -> RP, v: nat, m: nat)
    requires wf(d, n), n >= 0, sinv(d, n, ws(0)), run_ok(d, n, ws, rps), fair_lossy(rps), phi(n, ws(m)) <= v,
    ensures exists|K: nat| #![trigger ws(K)] K >= m && ws(K).peers[0].doc == ws(K).peers[1].doc,
    decreases v,
{
    assert(win4(rps, m));
    let k = choose|k: nat| #![trigger rps(k)] k >= m && good(rps(k)) && good(rps((k + 1) as nat)) && good(rps((k + 2) as nat)) && good(rps((k + 3) as nat));
    lemma_run_mono(d, n, ws, rps, m, k);
    lemma_run_sinv(d, n, ws, rps, k);
    if phi(n, ws(k)) == 0 {
        lemma_phi_zero(d, n, ws(k));
    } else {
        let w0 = ws(k);
        assert(phi(n, w0) > 0);
        // some direction has a gap
        let a = if cnt(gset(w0, 0), n as nat) > 0 { 0int } else { 1int };
        if cnt(gset(w0, 0), n as nat) == 0 && cnt(gset(w0, 1), n as nat) == 0 {
            // R sets are subsets of G sets, so their counts are 0 too
            cnt_mono(rset(w0, 0), gset(w0, 0), n as nat); cnt_mono(rset(w0, 1), gset(w0, 1), n as nat);
            assert(false);
        }
        assert(cnt(gset(w0, a), n as nat) > 0);
        cnt_pos(gset(w0, a), n as nat);
        assert(!w0.peers[1 - a].doc.subset_of(w0.peers[a].doc));
        lemma_run_at(d, n, ws, rps, k);
        lemma_run_at(d, n, ws, rps, (k + 1) as nat);
        lemma_run_at(d, n, ws, rps, (k + 2) as nat);
        lemma_run_at(d, n, ws, rps, (k + 3) as nat);
        lemma_window(d, n, w0, rps(k), rps((k + 1) as nat), rps((k + 2) as nat), rps((k + 3) as nat), a);
        lemma_live_from(d, n, ws, rps, (v - 1) as nat, (k + 4) as nat);
    }
}

// THEOREM (liveness): any fair-lossy run from a world satisfying sinv reaches identical docs.
pub proof fn theorem_liveness(d: Deps, n: int, ws: spec_fn(nat) -> World, rps: spec_fn(nat) -> RP)
    requires wf(d, n), sinv(d, n, ws(0)), run_ok(d, n, ws, rps), fair_lossy(rps),
    ensures exists|K: nat| #![trigger ws(K)] ws(K).peers[0].doc == ws(K).peers[1].doc,
{
    lemma_live_from(d, n, ws, rps, phi(n, ws(0)), 0);
}

// docs stay identical once identical (so "eventually equal" is "eventually always equal")
pub proof fn theorem_stays_equal(d: Deps, n: int, ws: spec_fn(nat) -> World, rps: spec_fn(nat) -> RP, i: nat, j: nat)
    requires wf(d, n), sinv(d, n, ws(0)), run_ok(d, n, ws, rps), i <= j, ws(i).peers[0].doc == ws(i).peers[1].doc,
    ensures ws(j).peers[0].doc == ws(j).peers[1].doc, decreases j - i,
{
    if i < j {
        theorem_stays_equal(d, n, ws, rps, i, (j - 1) as nat);
        let w = ws((j - 1) as nat);
        lemma_run_sinv(d, n, ws, rps, (j - 1) as nat);
        lemma_run_at(d, n, ws, rps, (j - 1) as nat);
        lemma_round(d, n, w, rps((j - 1) as nat));
        let w2 = ws(j);
        assert(rel(w, w2));
        assert(rel_i(w, w2, 0) && rel_i(w, w2, 1));
        assert(w.peers[0].doc.union(w.peers[1].doc) =~= w.peers[0].doc);
        assert(w2.peers[0].doc =~= w2.peers[1].doc) by {
            assert forall|x: int| w2.peers[0].doc.contains(x) implies w2.peers[1].doc.contains(x) by {
                assert(w.peers[0].doc.union(w.peers[1].doc).contains(x));
                assert(w.peers[1].doc.contains(x));
            }
            assert forall|x: int| w2.peers[1].doc.contains(x) implies w2.peers[0].doc.contains(x) by {
                assert(w.peers[1].doc.union(w.peers[0].doc).contains(x));
                assert(w.peers[0].doc.contains(x));
            }
        }
    }
}

// Every round is a sequence of model steps (so a run of rounds is an execution of the model).
pub proof fn lemma_round_is_model_steps(d: Deps, n: int, w: World, rp: RP)
    requires rvalid(d, n, w, rp),
    ensures
        next(d, n, w, Step::Timeout { who: 0 }, rw1(d, n, w)),
        next(d, n, rw1(d, n, w), Step::Timeout { who: 1 }, rw2(d, n, w)),
        next(d, n, rw2(d, n, w), Step::Gen { who: 0, bloom: rp.ba, fake: rp.fa }, rw3(d, n, w, rp)),
        next(d, n, rw3(d, n, w, rp), Step::Gen { who: 1, bloom: rp.bb, fake: rp.fb }, rw4(d, n, w, rp)),
        (match msg_a(d, n, w, rp) { Some(m) => next(d, n, rw4(d, n, w, rp), st5(rp, m), rw5(d, n, w, rp)), None => true }),
        (match msg_b(d, n, w, rp) { Some(m) => next(d, n, rw5(d, n, w, rp), st6(rp, m), rw6(d, n, w, rp)), None => true }),
{}

// Liveness from any world reachable by the fixed model (including worlds stuck under the original protocol).
pub proof fn theorem_liveness_reachable(d: Deps, n: int, w: World, k: nat, ws: spec_fn(nat) -> World, rps: spec_fn(nat) -> RP)
    requires wf(d, n), reachable(d, n, w, k), ws(0) == w, run_ok(d, n, ws, rps), fair_lossy(rps),
    ensures exists|K: nat| #![trigger ws(K)] ws(K).peers[0].doc == ws(K).peers[1].doc,
{
    theorem_sinv_reachable(d, n, w, k);
    theorem_liveness(d, n, ws, rps);
}

// =====================================================================================
// Part 9: executable refinement of the patch.  EState mirrors the fields of sync::State that the model uses
// (types simplified: hashes are u64, sets are Vec).  on_timeout is the body of the proposed State::on_timeout.
// =====================================================================================
pub struct EHave { pub last_sync: Vec<u64>, pub bloom: Vec<u64> }
pub struct EState {
    pub shared_heads: Vec<u64>, pub last_sent_heads: Vec<u64>,
    pub their_heads: Option<Vec<u64>>, pub their_need: Option<Vec<u64>>, pub their_have: Option<Vec<EHave>>,
    pub sent_hashes: Vec<u64>, pub in_flight: bool, pub have_responded: bool, pub needs_reset: bool,
}
pub open spec fn vset(v: Seq<u64>) -> ISet<int> { ISet::new(|x: int| exists|i: int| 0 <= i < v.len() && v[i] as int == x) }
pub open spec fn abs_have(h: EHave) -> Have { Have { last_sync: vset(h.last_sync@), bloom: vset(h.bloom@) } }
pub open spec fn abs_opt(o: Option<Vec<u64>>) -> Option<ISet<int>> { match o { Some(v) => Some(vset(v@)), None => None } }
// abstraction: the doc and the change queue live in the Automerge document, not in State
pub open spec fn abs(s: EState, doc: ISet<int>, queue: ISet<int>) -> Peer {
    Peer {
        doc: doc, queue: queue, shared_heads: vset(s.shared_heads@), last_sent_heads: vset(s.last_sent_heads@),
        their_heads: abs_opt(s.their_heads), their_need: abs_opt(s.their_need),
        their_have: match s.their_have { Some(v) => Some(Seq::new(v@.len(), |i: int| abs_have(v@[i]))), None => None },
        sent_hashes: vset(s.sent_hashes@), in_flight: s.in_flight, have_responded: s.have_responded, needs_reset: s.needs_reset,
    }
}
impl EState {
    // proposed:  pub fn on_timeout(&mut self) { self.sent_hashes.clear(); self.in_flight = false; }
    pub fn on_timeout(&mut self)
        ensures
            forall|doc: ISet<int>, queue: ISet<int>| abs(*final(self), doc, queue) == tmo(abs(*old(self), doc, queue)),
            final(self).shared_heads == old(self).shared_heads, final(self).last_sent_heads == old(self).last_sent_heads,
            final(self).their_heads == old(self).their_heads, final(self).their_need == old(self).their_need,
            final(self).their_have == old(self).their_have, final(self).have_responded == old(self).have_responded,
            final(self).needs_reset == old(self).needs_reset,
            final(self).sent_hashes@.len() == 0, final(self).in_flight == false,
    {
        self.sent_hashes.clear();
        self.in_flight = false;
        proof {
            assert forall|doc: ISet<int>, queue: ISet<int>| abs(*final(self), doc, queue) == tmo(abs(*old(self), doc, queue)) by {
                assert(vset(self.sent_hashes@) =~= ISet::<int>::empty());
            }
        }
    }
}

fn main() {}

// =====================================================================================
// Part 10 (vlm45_amproof): general runs.  A block is either a lock-step round (as above) or ONE arbitrary
// model step other than Edit: deliver any pending (stale, reordered) message, deliver-and-keep (duplicate),
// Drop, Gen, Timeout, SetReset, by either peer, in any order.  Fairness: infinitely often, 4 consecutive
// blocks are loss-free rounds.  Conclusion: docs become identical and stay identical.
// =====================================================================================
pub open spec fn blk_ok(d: Deps, n: int, w: World, isr: bool, rp: RP, st: Step, w2: World) -> bool {
    if isr { rvalid(d, n, w, rp) && w2 == rw6(d, n, w, rp) } else { next(d, n, w, st, w2) && passive_step(st) }
}
pub open spec fn grun_ok(d: Deps, n: int, ws: spec_fn(nat) -> World, isr: spec_fn(nat) -> bool, rps: spec_fn(nat) -> RP, sts: spec_fn(nat) -> Step) -> bool {
    forall|k: nat| #![trigger rps(k)] blk_ok(d, n, ws(k), isr(k), rps(k), sts(k), ws((k + 1) as nat))
}
pub open spec fn gr(isr: spec_fn(nat) -> bool, rps: spec_fn(nat) -> RP, k: nat) -> bool { isr(k) && good(rps(k)) }
pub open spec fn gwin4(isr: spec_fn(nat) -> bool, rps: spec_fn(nat) -> RP, m: nat) -> bool {
    exists|k: nat| #![trigger rps(k)] k >= m && gr(isr, rps, k) && gr(isr, rps, (k + 1) as nat)
        && gr(isr, rps, (k + 2) as nat) && gr(isr, rps, (k + 3) as nat)
}
pub open spec fn gfair(isr: spec_fn(nat) -> bool, rps: spec_fn(nat) -> RP) -> bool { forall|m: nat| #[trigger] gwin4(isr, rps, m) }

proof fn lemma_grun_at(d: Deps, n: int, ws: spec_fn(nat) -> World, isr: spec_fn(nat) -> bool, rps: spec_fn(nat) -> RP, sts: spec_fn(nat) -> Step, k: nat)
    requires grun_ok(d, n, ws, isr, rps, sts),
    ensures blk_ok(d, n, ws(k), isr(k), rps(k), sts(k), ws((k + 1) as nat)),
{ let _ = rps(k); }
proof fn lemma_blk(d: Deps, n: int, w: World, isr: bool, rp: RP, st: Step, w2: World)
    requires wf(d, n), sinv(d, n, w), blk_ok(d, n, w, isr, rp, st, w2),
    ensures sinv(d, n, w2), rel(w, w2),
{
    if isr { lemma_round(d, n, w, rp); } else { lemma_one(d, n, w, st, w2); }
}
proof fn lemma_grun_sinv(d: Deps, n: int, ws: spec_fn(nat) -> World, isr: spec_fn(nat) -> bool, rps: spec_fn(nat) -> RP, sts: spec_fn(nat) -> Step, k: nat)
    requires wf(d, n), sinv(d, n, ws(0)), grun_ok(d, n, ws, isr, rps, sts), ensures sinv(d, n, ws(k)), decreases k,
{
    if k > 0 {
        let j = (k - 1) as nat;
        lemma_grun_sinv(d, n, ws, isr, rps, sts, j);
        lemma_grun_at(d, n, ws, isr, rps, sts, j);
        lemma_blk(d, n, ws(j), isr(j), rps(j), sts(j), ws(k));
    }
}
proof fn lemma_grun_rel(d: Deps, n: int, ws: spec_fn(nat) -> World, isr: spec_fn(nat) -> bool, rps: spec_fn(nat) -> RP, sts: spec_fn(nat) -> Step, i: nat, j: nat)
    requires wf(d, n), sinv(d, n, ws(0)), grun_ok(d, n, ws, isr, rps, sts), i <= j,
    ensures rel(ws(i), ws(j)), ws(i).peers.len() == 2, ws(j).peers.len() == 2, decreases j - i,
{
    lemma_grun_sinv(d, n, ws, isr, rps, sts, i);
    lemma_grun_sinv(d, n, ws, isr, rps, sts, j);
    assert(inv(d, n, ws(i)) && inv(d, n, ws(j)));
    if i < j {
        let p = (j - 1) as nat;
        lemma_grun_rel(d, n, ws, isr, rps, sts, i, p);
        lemma_grun_sinv(d, n, ws, isr, rps, sts, p);
        lemma_grun_at(d, n, ws, isr, rps, sts, p);
        lemma_blk(d, n, ws(p), isr(p), rps(p), sts(p), ws(j));
        lemma_rel_trans(ws(i), ws(p), ws(j));
    } else { lemma_rel_refl(ws(i)); }
}
proof fn lemma_glive_from(d: Deps, n: int, ws: spec_fn(nat) -> World, isr: spec_fn(nat) -> bool, rps: spec_fn(nat) -> RP, sts: spec_fn(nat) -> Step, v: nat, m: nat)
    requires wf(d, n), n >= 0, sinv(d, n, ws(0)), grun_ok(d, n, ws, isr, rps, sts), gfair(isr, rps), phi(n, ws(m)) <= v,
    ensures exists|K: nat| #![trigger ws(K)] K >= m && ws(K).peers[0].doc == ws(K).peers[1].doc,
    decreases v,
{
    assert(gwin4(isr, rps, m));
    let k = choose|k: nat| #![trigger rps(k)] k >= m && gr(isr, rps, k) && gr(isr, rps, (k + 1) as nat) && gr(isr, rps, (k + 2) as nat) && gr(isr, rps, (k + 3) as nat);
    lemma_grun_rel(d, n, ws, isr, rps, sts, m, k);
    lemma_phi_le(n, ws(m), ws(k));
    lemma_grun_sinv(d, n, ws, isr, rps, sts, k);
    if phi(n, ws(k)) == 0 {
        lemma_phi_zero(d, n, ws(k));
    } else {
        let w0 = ws(k);
        let a = if cnt(gset(w0, 0), n as nat) > 0 { 0int } else { 1int };
        if cnt(gset(w0, 0), n as nat) == 0 && cnt(gset(w0, 1), n as nat) == 0 {
            cnt_mono(rset(w0, 0), gset(w0, 0), n as nat); cnt_mono(rset(w0, 1), gset(w0, 1), n as nat);
            assert(false);
        }
        cnt_pos(gset(w0, a), n as nat);
        assert(!w0.peers[1 - a].doc.subset_of(w0.peers[a].doc));
        lemma_grun_at(d, n, ws, isr, rps, sts, k);
        lemma_grun_at(d, n, ws, isr, rps, sts, (k + 1) as nat);
        lemma_grun_at(d, n, ws, isr, rps, sts, (k + 2) as nat);
        lemma_grun_at(d, n, ws, isr, rps, sts, (k + 3) as nat);
        lemma_window(d, n, w0, rps(k), rps((k + 1) as nat), rps((k + 2) as nat), rps((k + 3) as nat), a);
        lemma_glive_from(d, n, ws, isr, rps, sts, (v - 1) as nat, (k + 4) as nat);
    }
}
// THEOREM (general liveness)
pub proof fn theorem_gliveness(d: Deps, n: int, w: World, k0: nat, ws: spec_fn(nat) -> World, isr: spec_fn(nat) -> bool, rps: spec_fn(nat) -> RP, sts: spec_fn(nat) -> Step)
    requires wf(d, n), reachable(d, n, w, k0), ws(0) == w, grun_ok(d, n, ws, isr, rps, sts), gfair(isr, rps),
    ensures exists|K: nat| #![trigger ws(K)] ws(K).peers[0].doc == ws(K).peers[1].doc,
{
    theorem_sinv_reachable(d, n, w, k0);
    lemma_glive_from(d, n, ws, isr, rps, sts, phi(n, ws(0)), 0);
}
// THEOREM (general stability): once equal, docs stay equal under any blocks.
pub proof fn theorem_gstays_equal(d: Deps, n: int, ws: spec_fn(nat) -> World, isr: spec_fn(nat) -> bool, rps: spec_fn(nat) -> RP, sts: spec_fn(nat) -> Step, i: nat, j: nat)
    requires wf(d, n), sinv(d, n, ws(0)), grun_ok(d, n, ws, isr, rps, sts), i <= j, ws(i).peers[0].doc == ws(i).peers[1].doc,
    ensures ws(j).peers[0].doc == ws(j).peers[1].doc,
{
    lemma_grun_rel(d, n, ws, isr, rps, sts, i, j);
    let w = ws(i); let w2 = ws(j);
    assert(rel_i(w, w2, 0) && rel_i(w, w2, 1));
    assert(w2.peers[0].doc =~= w2.peers[1].doc) by {
        assert forall|x: int| w2.peers[0].doc.contains(x) implies w2.peers[1].doc.contains(x) by {
            assert(w.peers[0].doc.union(w.peers[1].doc).contains(x)); assert(w.peers[1].doc.contains(x));
        }
        assert forall|x: int| w2.peers[1].doc.contains(x) implies w2.peers[0].doc.contains(x) by {
            assert(w.peers[1].doc.union(w.peers[0].doc).contains(x)); assert(w.peers[0].doc.contains(x));
        }
    }
}
// Not vacuous: a stale delivery between rounds is a legal block (any guard-satisfying non-Edit step is).
pub proof fn lemma_block_exists(d: Deps, n: int, w: World, st: Step)
    requires guard(d, n, w, st), passive_step(st),
    ensures blk_ok(d, n, w, false, arbitrary(), st, apply(d, n, w, st)),
{}
}

// =====================================================================================
// Part 11 (vlm47_amcode/net): the samod session layer, composed with the model above.
// samod drives one automerge sync::State per (document, ConnectionId). Network assumption:
// the transport is a reliable in-order stream, so each direction is a FIFO queue. State is
// created fresh when the connection is added, and thrown away with the connection. Mid-connection,
// samod re-creates the state of ONE side in reset_sync_state / prepare_request / set_share_config
// (Fresh), and it may silently drop a received message (DropRecv: decode/apply error, policy denial).
// =====================================================================================
verus! {

pub struct FW { pub peers: Seq<Peer>, pub q: Seq<Seq<Msg>> }
pub open spec fn qset(s: Seq<Msg>) -> ISet<Msg> { ISet::new(|m: Msg| s.contains(m)) }
pub open spec fn abs_w(fw: FW) -> World { World { peers: fw.peers, net: Seq::new(fw.q.len(), |i: int| qset(fw.q[i])) } }
// sync::State::new() / new_read_only() / set_read_only(true);set_read_only(false) (nr = needs_reset)
pub open spec fn fresh(p: Peer, nr: bool) -> Peer {
    Peer { shared_heads: ISet::empty(), last_sent_heads: ISet::empty(), their_heads: None,
           their_have: Some(Seq::empty()), their_need: None, sent_hashes: ISet::empty(),
           in_flight: false, have_responded: false, needs_reset: nr, ..p }
}
pub enum SStep {
    Edit { who: int, c: int },
    Gen { who: int, bloom: ISet<int>, fake: bool },
    Patch { who: int, h: ISet<int> },      // samod: self.sync_state.last_sent_heads.clone_from(&msg.heads)
    Recv { who: int, s2: ISet<int> },      // oldest message of the other direction
    DropRecv { who: int, touch: bool, clear: bool }, // oldest message discarded; touch: automerge returned Err, which sets in_flight=false (and maybe clears sent_hashes)
    Fresh { who: int, nr: bool },          // one side re-creates its State
    Reconnect,                             // both Sync states re-created, both directions emptied
    Timeout { who: int },                  // State::on_timeout (opt-in with_sync_timeout)
}
pub open spec fn sguard(d: Deps, n: int, fw: FW, st: SStep) -> bool {
    match st {
        SStep::Edit { who, c } => guard(d, n, abs_w(fw), Step::Edit { who, c }),
        SStep::Gen { who, bloom, fake } => guard(d, n, abs_w(fw), Step::Gen { who, bloom, fake }),
        SStep::Patch { who, h } => who == 0 || who == 1,
        SStep::Recv { who, s2 } => (who == 0 || who == 1) && fw.q.len() == 2 && fw.q[1 - who].len() > 0
            && guard(d, n, abs_w(fw), Step::Recv { who, m: fw.q[1 - who][0], s2, keep: true }),
        SStep::DropRecv { who, touch, clear } => (who == 0 || who == 1) && fw.q.len() == 2 && fw.q[1 - who].len() > 0,
        SStep::Fresh { who, nr } => who == 0 || who == 1,
        SStep::Reconnect => true,
        SStep::Timeout { who } => who == 0 || who == 1,
    }
}
pub open spec fn sapply(d: Deps, n: int, fw: FW, st: SStep) -> FW {
    match st {
        SStep::Edit { who, c } => { let p = fw.peers[who]; FW { peers: fw.peers.update(who, Peer { doc: p.doc.insert(c), ..p }), q: fw.q } }
        SStep::Gen { who, bloom, fake } => {
            let r = gen(d, n, fw.peers[who], bloom, fake);
            FW { peers: fw.peers.update(who, r.0),
                 q: match r.1 { Some(m) => fw.q.update(who, fw.q[who].push(m)), None => fw.q } }
        }
        SStep::Patch { who, h } => { let p = fw.peers[who]; FW { peers: fw.peers.update(who, Peer { last_sent_heads: h, ..p }), q: fw.q } }
        SStep::Recv { who, s2 } => {
            let m = fw.q[1 - who][0];
            FW { peers: fw.peers.update(who, recv(d, n, fw.peers[who], m, s2)),
                 q: fw.q.update(1 - who, fw.q[1 - who].subrange(1, fw.q[1 - who].len() as int)) }
        }
        SStep::DropRecv { who, touch, clear } => FW { peers: if touch { let p = fw.peers[who];
                fw.peers.update(who, Peer { in_flight: false, sent_hashes: if clear { ISet::empty() } else { p.sent_hashes }, ..p }) } else { fw.peers }, q: fw.q.update(1 - who, fw.q[1 - who].subrange(1, fw.q[1 - who].len() as int)) },
        SStep::Fresh { who, nr } => FW { peers: fw.peers.update(who, fresh(fw.peers[who], nr)), q: fw.q },
        SStep::Reconnect => FW { peers: seq![fresh(fw.peers[0], false), fresh(fw.peers[1], false)], q: seq![Seq::<Msg>::empty(), Seq::<Msg>::empty()] },
        SStep::Timeout { who } => FW { peers: fw.peers.update(who, tmo(fw.peers[who])), q: fw.q },
    }
}
pub open spec fn snext(d: Deps, n: int, fw: FW, st: SStep, fw2: FW) -> bool { sguard(d, n, fw, st) && fw2 == sapply(d, n, fw, st) }

proof fn lemma_qset_push(s: Seq<Msg>, m: Msg)
    ensures qset(s.push(m)) =~= qset(s).insert(m),
{
    assert forall|x: Msg| qset(s.push(m)).contains(x) == qset(s).insert(m).contains(x) by {
        if x == m { assert(s.push(m)[s.len() as int] == m); }
        else if s.push(m).contains(x) { let k = choose|k: int| 0 <= k < s.push(m).len() && s.push(m)[k] == x; assert(k < s.len()); assert(s[k] == x); }
        if s.contains(x) { let k = choose|k: int| 0 <= k < s.len() && s[k] == x; assert(s.push(m)[k] == x); }
    }
}

proof fn lemma_qset_pop(s: Seq<Msg>)
    requires s.len() > 0,
    ensures
        s.subrange(1, s.len() as int).contains(s[0]) ==> qset(s.subrange(1, s.len() as int)) =~= qset(s),
        !s.subrange(1, s.len() as int).contains(s[0]) ==> qset(s.subrange(1, s.len() as int)) =~= qset(s).remove(s[0]),
{
    let t = s.subrange(1, s.len() as int);
    assert forall|x: Msg| t.contains(x) implies s.contains(x) by {
        let k = choose|k: int| 0 <= k < t.len() && t[k] == x; assert(s[k + 1] == x);
    }
    assert forall|x: Msg| s.contains(x) && x != s[0] implies t.contains(x) by {
        let k = choose|k: int| 0 <= k < s.len() && s[k] == x; assert(k >= 1); assert(t[k - 1] == x);
    }
    assert(s.contains(s[0]));
    if t.contains(s[0]) {
        assert forall|x: Msg| qset(t).contains(x) == qset(s).contains(x) by {}
    } else {
        assert forall|x: Msg| qset(t).contains(x) == qset(s).remove(s[0]).contains(x) by {}
    }
}

// steps that keep docs/queues and only reset or shrink sync bookkeeping and messages
proof fn lemma_core(d: Deps, n: int, w: World, w2: World)
    requires wf(d, n), sinv(d, n, w), w2.peers.len() == 2, w2.net.len() == 2,
        forall|i: int| 0 <= i < 2 ==> (
            #[trigger] w2.peers[i].doc == w.peers[i].doc && w2.peers[i].queue == w.peers[i].queue
            && (w2.peers[i].their_heads == w.peers[i].their_heads || w2.peers[i].their_heads == None::<ISet<int>>)
            && (w2.peers[i].shared_heads == w.peers[i].shared_heads || w2.peers[i].shared_heads == ISet::<int>::empty())
            && (w2.peers[i].their_have == w.peers[i].their_have || w2.peers[i].their_have == Some(Seq::<Have>::empty()))
            && (forall|m: Msg| w2.net[i].contains(m) ==> w.net[i].contains(m))),
    ensures sinv(d, n, w2), rel(w, w2),
{
    assert(w.peers.len() == 2 && w.net.len() == 2);
    assert forall|i: int| 0 <= i < 2 implies peer_inv(d, n, w2, i) && xinv_p(d, n, w2, i) by {
        assert(peer_inv(d, n, w, i) && xinv_p(d, n, w, i));
        assert(w2.peers[i].doc == w.peers[i].doc && w2.peers[1 - i].doc == w.peers[1 - i].doc);
        let p = w.peers[i]; let p2 = w2.peers[i];
        if p2.their_heads != None::<ISet<int>> { assert(p2.their_heads == p.their_heads); }
        assert(p2.shared_heads.subset_of(w2.peers[1 - i].doc));
        match p2.their_have {
            Some(h) => {
                if p2.their_have != Some(Seq::<Have>::empty()) { assert(p2.their_have == p.their_have); }
            }
            None => { assert(p2.their_have == p.their_have); }
        }
    }
    assert(peer_inv(d, n, w2, 0) && peer_inv(d, n, w2, 1) && xinv_p(d, n, w2, 0) && xinv_p(d, n, w2, 1));
    assert(rel_i(w, w2, 0) && rel_i(w, w2, 1)) by {
        assert(w2.peers[0].doc == w.peers[0].doc && w2.peers[1].doc == w.peers[1].doc);
        assert(w2.peers[0].queue == w.peers[0].queue && w2.peers[1].queue == w.peers[1].queue);
    }
}
// lift: a FIFO step that is a model step maps onto it
proof fn lemma_lift(d: Deps, n: int, fw: FW, ms: Step, fw2: FW)
    requires wf(d, n), sinv(d, n, abs_w(fw)), next(d, n, abs_w(fw), ms, abs_w(fw2)), ensures sinv(d, n, abs_w(fw2)),
{
    lemma_step(d, n, abs_w(fw), ms, abs_w(fw2));
    lemma_xstep(d, n, abs_w(fw), ms, abs_w(fw2));
}

pub proof fn lemma_sstep(d: Deps, n: int, fw: FW, st: SStep, fw2: FW)
    requires wf(d, n), sinv(d, n, abs_w(fw)), snext(d, n, fw, st, fw2),
    ensures sinv(d, n, abs_w(fw2)), !(st is Edit) ==> rel(abs_w(fw), abs_w(fw2)),
{
    let w = abs_w(fw);
    assert(fw.peers.len() == 2 && fw.q.len() == 2);
    match st {
        SStep::Edit { who, c } => {
            let ms = Step::Edit { who, c };
            let w2 = apply(d, n, w, ms);
            assert(abs_w(fw2).peers =~= w2.peers);
            assert(abs_w(fw2).net =~~= w2.net);
            assert(abs_w(fw2) == w2);
            lemma_lift(d, n, fw, ms, fw2);
        }
        SStep::Gen { who, bloom, fake } => {
            let ms = Step::Gen { who, bloom, fake };
            let w2 = apply(d, n, w, ms);
            assert(abs_w(fw2).peers =~= w2.peers);
            assert(abs_w(fw2).net.len() == w2.net.len());
            assert forall|i: int| 0 <= i < 2 implies abs_w(fw2).net[i] =~= w2.net[i] by {
                if let Some(m) = gen(d, n, fw.peers[who], bloom, fake).1 {
                    if i == who {
                        lemma_qset_push(fw.q[who], m);
                        assert(fw2.q[i] == fw.q[who].push(m));
                    }
                }
            }
            assert(abs_w(fw2).net =~= w2.net);
            assert(abs_w(fw2) == w2);
            lemma_lift(d, n, fw, ms, fw2);
            lemma_rel_step(d, n, w, ms, w2);
        }
        SStep::Recv { who, s2 } => {
            let m = fw.q[1 - who][0];
            let tl = fw.q[1 - who].subrange(1, fw.q[1 - who].len() as int);
            let keep = tl.contains(m);
            let ms = Step::Recv { who, m, s2, keep };
            let w2 = apply(d, n, w, ms);
            lemma_qset_pop(fw.q[1 - who]);
            assert(abs_w(fw2).peers =~= w2.peers);
            assert(abs_w(fw2).net.len() == w2.net.len());
            assert(qset(fw.q[1 - who]).contains(m)) by { assert(fw.q[1 - who].contains(m)); }
            assert forall|i: int| 0 <= i < 2 implies abs_w(fw2).net[i] =~= w2.net[i] by {
                if i == 1 - who { assert(fw2.q[i] == tl); } else { assert(fw2.q[i] == fw.q[i]); }
            }
            assert(abs_w(fw2).net =~= w2.net);
            assert(abs_w(fw2) == w2);
            lemma_lift(d, n, fw, ms, fw2);
            lemma_rel_step(d, n, w, ms, w2);
        }
        SStep::DropRecv { who, touch, clear } => {
            let m = fw.q[1 - who][0];
            let tl = fw.q[1 - who].subrange(1, fw.q[1 - who].len() as int);
            lemma_qset_pop(fw.q[1 - who]);
            assert(fw.q[1 - who].contains(m));
            assert forall|i: int| 0 <= i < 2 implies (
                #[trigger] abs_w(fw2).peers[i].doc == w.peers[i].doc && abs_w(fw2).peers[i].queue == w.peers[i].queue) by {}
            assert forall|i: int, mm: Msg| 0 <= i < 2 && #[trigger] abs_w(fw2).net[i].contains(mm) implies w.net[i].contains(mm) by {
                if i == 1 - who { assert(fw2.q[i] == tl); assert(tl.contains(mm)); let k = choose|k: int| 0 <= k < tl.len() && tl[k] == mm; assert(fw.q[i][k + 1] == mm); }
                else { assert(fw2.q[i] == fw.q[i]); }
            }
            lemma_core(d, n, w, abs_w(fw2));
        }
        SStep::Patch { who, h } => {
            assert forall|i: int| 0 <= i < 2 implies (
                #[trigger] abs_w(fw2).peers[i].doc == w.peers[i].doc && abs_w(fw2).peers[i].queue == w.peers[i].queue) by {}
            assert forall|i: int, m: Msg| 0 <= i < 2 && #[trigger] abs_w(fw2).net[i].contains(m) implies w.net[i].contains(m) by {}
            assert(abs_w(fw2).peers[who].their_heads == w.peers[who].their_heads);
            lemma_core(d, n, w, abs_w(fw2));
        }
        SStep::Fresh { who, nr } => {
            lemma_core(d, n, w, abs_w(fw2));
        }
        SStep::Reconnect => {
            assert(abs_w(fw2).net.len() == 2);
            lemma_core(d, n, w, abs_w(fw2));
        }
        SStep::Timeout { who } => {
            let ms = Step::Timeout { who };
            let w2 = apply(d, n, w, ms);
            assert(abs_w(fw2).peers =~= w2.peers);
            assert(abs_w(fw2).net =~= w2.net);
            assert(abs_w(fw2) == w2);
            lemma_lift(d, n, fw, ms, fw2);
            lemma_rel_step(d, n, w, ms, w2);
        }
    }
}
}

verus! {
pub enum BStep { Gen { bloom: ISet<int>, fake: bool }, Patch { h: ISet<int> } }
pub open spec fn bstep(d: Deps, n: int, pm: (Peer, Seq<Msg>), s: BStep) -> (Peer, Seq<Msg>) {
    match s {
        BStep::Gen { bloom, fake } => { let r = gen(d, n, pm.0, bloom, fake);
            (r.0, match r.1 { Some(m) => pm.1.push(m), None => pm.1 }) }
        BStep::Patch { h } => (Peer { last_sent_heads: h, ..pm.0 }, pm.1),
    }
}
pub open spec fn bguard(d: Deps, n: int, p: Peer, s: BStep) -> bool {
    match s { BStep::Gen { bloom, fake } => p.doc.difference(closure(d, n, p.shared_heads)).subset_of(bloom), BStep::Patch { h } => true }
}
pub open spec fn brun(d: Deps, n: int, p0: Peer, steps: Seq<BStep>) -> (Peer, Seq<Msg>) decreases steps.len() {
    if steps.len() == 0 { (p0, Seq::empty()) } else { bstep(d, n, brun(d, n, p0, steps.drop_last()), steps.last()) }
}
pub open spec fn bok(d: Deps, n: int, p0: Peer, steps: Seq<BStep>) -> bool decreases steps.len() {
    if steps.len() == 0 { true } else { bok(d, n, p0, steps.drop_last()) && bguard(d, n, brun(d, n, p0, steps.drop_last()).0, steps.last()) }
}
pub open spec fn batch_conf(d: Deps, n: int, p0: Peer, p1: Peer, msgs: Seq<Msg>) -> bool {
    exists|steps: Seq<BStep>| bok(d, n, p0, steps) && brun(d, n, p0, steps) == (p1, msgs)
}
pub proof fn lemma_bstep(d: Deps, n: int, p0: Peer, steps: Seq<BStep>, s: BStep)
    requires bok(d, n, p0, steps), bguard(d, n, brun(d, n, p0, steps).0, s),
    ensures bok(d, n, p0, steps.push(s)), brun(d, n, p0, steps.push(s)) == bstep(d, n, brun(d, n, p0, steps), s),
{ assert(steps.push(s).drop_last() =~= steps); assert(steps.push(s).last() == s); }
pub open spec fn recv_conf(d: Deps, n: int, p0: Peer, doc0: ADoc, m: Msg, p1: Peer, doc1: ADoc, ok: bool) -> bool {
    if ok { exists|s2: ISet<int>| doc1.dset() == s2 && drain_ok(d, doc0.dset(), doc0.queue().union(m.changes), s2)
                && bounded(doc0.queue().union(m.changes), n) && (m.changes == ISet::<int>::empty() ==> s2 == doc0.dset())
                && p1 == recv(d, n, p0, m, s2) }
    else { doc1.dset() == doc0.dset() && doc1.queue() == doc0.queue()
                && (p1 == Peer { in_flight: false, sent_hashes: ISet::empty(), ..p0 } || p1 == Peer { in_flight: false, ..p0 }) }
}
}

// =====================================================================================
// Part 12 (vlm47_amcode/net): the samod code, conformance to the session model.
// Copy of samod-core/src/actors/document/peer_doc_connection.rs functions, minimal labelled changes
// (CHANGE tags; see ../verus/diff_orig.sh).  automerge itself is trusted through external_body specs
// (a sibling agent proves those against the same model).
// =====================================================================================
verus! {
pub struct ES { pub e: EState, pub read_only: bool }       // CHANGE C1: automerge sync::State = model fields + read_only
#[verifier::external_body] pub struct ADoc;                // CHANGE C2: automerge::Automerge, opaque
#[verifier::external_body] pub struct EMsg;                // CHANGE C3: sync::Message, opaque
impl EMsg { pub uninterp spec fn view(&self) -> Msg; }
impl ADoc { pub uninterp spec fn dset(&self) -> ISet<int>; pub uninterp spec fn queue(&self) -> ISet<int>; }
pub uninterp spec fn the_d() -> Deps;
pub uninterp spec fn the_n() -> int;
pub open spec fn aps(s: ES, doc: ADoc) -> Peer { abs(s.e, doc.dset(), doc.queue()) }
pub open spec fn old_shared(p: Peer) -> ISet<int> { p.shared_heads }
pub open spec fn oview(r: Option<EMsg>) -> Option<Msg> { match r { Some(m) => Some(m.view()), None => None } }

// ---- trusted automerge specs ----
#[verifier::external_body]
fn vec_copy(v: &Vec<u64>) -> (r: Vec<u64>) ensures r@ == v@ { v.clone() }
#[verifier::external_body]
fn am_heads(doc: &ADoc) -> (h: Vec<u64>) ensures vset(h@) == heads(the_d(), doc.dset()) { unimplemented!() }
#[verifier::external_body]
fn emsg_heads(m: &EMsg) -> (h: Vec<u64>) ensures vset(h@) == m.view().heads { unimplemented!() }
// TRUSTED: change-hash lists are sorted and unique, so Vec inequality = set inequality
#[verifier::external_body]
fn heads_ne(a: &Vec<u64>, b: &Vec<u64>) -> (r: bool) ensures r == (vset(a@) != vset(b@)) { unimplemented!() }
// doc.generate_sync_message(&mut state) (read-write state only; read_only branches are not modelled)
#[verifier::external_body]
fn am_generate(doc: &ADoc, st: &mut ES) -> (r: Option<EMsg>)
    requires !old(st).read_only,
    ensures !final(st).read_only,
        exists|bloom: ISet<int>, fake: bool|
            doc.dset().difference(closure(the_d(), the_n(), aps(*old(st), *doc).shared_heads)).subset_of(bloom)
            && (aps(*final(st), *doc), oview(r)) == gen(the_d(), the_n(), aps(*old(st), *doc), bloom, fake),
{ unimplemented!() }
// doc.receive_sync_message(&mut state, msg): Ok = model recv; Err = message dropped, in_flight cleared,
// sent_hashes possibly cleared (receive_sync_message_inner sets in_flight=false first; see sync.rs).
#[verifier::external_body]
fn am_receive(doc: &mut ADoc, st: &mut ES, msg: EMsg) -> (ok: bool)
    requires !old(st).read_only,
    ensures !final(st).read_only,
        recv_conf(the_d(), the_n(), aps(*old(st), *old(doc)), *old(doc), msg.view(), aps(*final(st), *final(doc)), *final(doc), ok),
{ unimplemented!() }

// ---- sync::State constructors and set_read_only (copied from automerge state.rs; their_capabilities dropped) ----
impl ES {
    pub fn new() -> (r: ES) ensures forall|doc: ISet<int>, queue: ISet<int>, p0: Peer| p0.doc == doc && p0.queue == queue ==>
        abs(r.e, doc, queue) == fresh(p0, false) { 
        let r = ES { e: EState { shared_heads: Vec::new(), last_sent_heads: Vec::new(), their_heads: None, their_need: None,
            their_have: Some(Vec::new()), sent_hashes: Vec::new(), in_flight: false, have_responded: false, needs_reset: false }, read_only: false };
        proof { assert forall|doc: ISet<int>, queue: ISet<int>, p0: Peer| p0.doc == doc && p0.queue == queue implies abs(r.e, doc, queue) == fresh(p0, false) by {
            assert(vset(r.e.shared_heads@) =~= ISet::<int>::empty()); assert(vset(r.e.last_sent_heads@) =~= ISet::<int>::empty());
            assert(vset(r.e.sent_hashes@) =~= ISet::<int>::empty());
            assert(abs(r.e, doc, queue).their_have == Some(Seq::<Have>::empty())) by { assert(Seq::new(0nat as nat, |i: int| abs_have(r.e.their_have.unwrap()@[i])) =~= Seq::<Have>::empty()); }
        } }
        r }
    pub fn new_read_only() -> (r: ES) ensures forall|doc: ISet<int>, queue: ISet<int>, p0: Peer| p0.doc == doc && p0.queue == queue ==>
        abs(r.e, doc, queue) == fresh(p0, false) {
        let mut r = ES::new(); r.read_only = true; r }
    // automerge State::set_read_only
    pub fn set_read_only(&mut self, read_only: bool) ensures
        forall|doc: ISet<int>, queue: ISet<int>, p0: Peer| p0.doc == doc && p0.queue == queue ==>
            (abs(final(self).e, doc, queue) == abs(old(self).e, doc, queue)
             || abs(final(self).e, doc, queue) == fresh(p0, true)
             || abs(final(self).e, doc, queue) == Peer { in_flight: false, have_responded: false, ..abs(old(self).e, doc, queue) }),
        old(self).read_only && !read_only ==> forall|doc: ISet<int>, queue: ISet<int>, p0: Peer| p0.doc == doc && p0.queue == queue ==>
            abs(final(self).e, doc, queue) == fresh(p0, true),
        final(self).read_only == read_only,
    {
        if self.read_only == read_only { return; }
        if self.read_only && !read_only {
            let r = ES::new();
            *self = ES { e: EState { needs_reset: true, ..r.e }, read_only: false };
            proof { assert forall|doc: ISet<int>, queue: ISet<int>, p0: Peer| p0.doc == doc && p0.queue == queue implies
                abs(self.e, doc, queue) == fresh(p0, true) by {
                    assert(abs(r.e, doc, queue) == fresh(p0, false));
                    assert(abs(self.e, doc, queue) == Peer { needs_reset: true, ..abs(r.e, doc, queue) });
            } }
        } else {
            self.read_only = true; self.e.in_flight = false; self.e.have_responded = false;
        }
    }
}

// ---- PeerDocConnection (samod) ----
pub struct PDC {
    pub sync_state: ES,
    pub can_write: bool,          // CHANGE C4: stands for self.can_write() (share_policy lookup)
    pub exchanged: bool,          // CHANGE C5: stands for state.last_sent.is_some() || state.last_received.is_some()
}

// a follow-up (message heads differ from the document heads) only comes from the fallback reset, which clears needs_reset
proof fn lemma_gen_followup(d: Deps, n: int, before: Peer, after: Peer, r: Option<Msg>, oh: ISet<int>)
    requires exists|bloom: ISet<int>, fake: bool| (after, r) == gen(d, n, before, bloom, fake),
        r is Some, r.unwrap().heads != oh, oh == heads(d, before.doc),
    ensures before.needs_reset, !after.needs_reset,
{
    let (bloom, fake) = choose|bloom: ISet<int>, fake: bool| (after, r) == gen(d, n, before, bloom, fake);
}
impl PDC {
    // original: peer_doc_connection.rs:53 reset_sync_state
    pub fn reset_sync_state(&mut self)
        ensures forall|doc: ISet<int>, queue: ISet<int>|
            abs(final(self).sync_state.e, doc, queue) == fresh(abs(old(self).sync_state.e, doc, queue), false),
    {
        self.sync_state = if self.can_write { ES::new() } else { ES::new_read_only() };
        proof { assert forall|doc: ISet<int>, queue: ISet<int>| abs(self.sync_state.e, doc, queue) == fresh(abs(old(self).sync_state.e, doc, queue), false) by {
            let p0 = abs(old(self).sync_state.e, doc, queue); assert(p0.doc == doc && p0.queue == queue); } }
    }
    // original: peer_doc_connection.rs:61 prepare_request
    pub fn prepare_request(&mut self)
        ensures
            old(self).exchanged ==> forall|doc: ISet<int>, queue: ISet<int>|
                abs(final(self).sync_state.e, doc, queue) == fresh(abs(old(self).sync_state.e, doc, queue), true),
            !old(self).exchanged ==> final(self).sync_state == old(self).sync_state,
    {
        if self.exchanged {                       // CHANGE C5
            self.sync_state.set_read_only(true);
            self.sync_state.set_read_only(false);
            // CHANGE C6: PeerDocState mirror updates (self.state.*, self.dirty) removed; they never write sync_state
            proof { assert forall|doc: ISet<int>, queue: ISet<int>| abs(self.sync_state.e, doc, queue) == fresh(abs(old(self).sync_state.e, doc, queue), true) by {
                let p0 = abs(old(self).sync_state.e, doc, queue); assert(p0.doc == doc && p0.queue == queue); } }
        }
    }
    // original: peer_doc_connection.rs:83 receive_sync_message
    // CHANGE C7: now/Duration/Instant and the PeerDocState mirror updates removed; result = Ok?
    pub fn receive_sync_message(&mut self, doc: &mut ADoc, msg: EMsg) -> (ok: bool)
        requires !old(self).sync_state.read_only,
        ensures !final(self).sync_state.read_only, final(self).can_write == old(self).can_write,
            recv_conf(the_d(), the_n(), aps(old(self).sync_state, *old(doc)), *old(doc), msg.view(), aps(final(self).sync_state, *final(doc)), *final(doc), ok),
    {
        let ok = am_receive(doc, &mut self.sync_state, msg);
        ok
    }

    // original: peer_doc_connection.rs:102 generate_sync_messages
    // CHANGE C8: PeerDocState mirror updates, timing, `dirty`, `now` removed; messages is Vec<EMsg>
    // CHANGE C9: `msg.heads != heads` is heads_ne on Vec<u64>
    pub fn generate_sync_messages(&mut self, doc: &ADoc) -> (messages: Vec<EMsg>)
        requires !old(self).sync_state.read_only,
        ensures !final(self).sync_state.read_only,
            batch_conf(the_d(), the_n(), aps(old(self).sync_state, *doc), aps(final(self).sync_state, *doc),
                       Seq::new(messages@.len(), |i: int| messages@[i].view())),
    {
        let heads = am_heads(doc);
        let mut messages: Vec<EMsg> = Vec::new();
        let ghost p0 = aps(self.sync_state, *doc);
        let ghost mut steps: Seq<BStep> = Seq::empty();
        loop
            invariant
                !self.sync_state.read_only,
                bok(the_d(), the_n(), p0, steps),
                brun(the_d(), the_n(), p0, steps) == (aps(self.sync_state, *doc), Seq::new(messages@.len(), |i: int| messages@[i].view())),
                vset(heads@) == crate::heads(the_d(), doc.dset()),
            decreases (if self.sync_state.e.needs_reset { 1nat } else { 0nat }),
        {
            let ghost before = aps(self.sync_state, *doc);
            let r = am_generate(doc, &mut self.sync_state);
            proof {
                let (bloom, fake) = choose|bloom: ISet<int>, fake: bool|
                    doc.dset().difference(closure(the_d(), the_n(), old_shared(before))).subset_of(bloom)
                    && (aps(self.sync_state, *doc), oview(r)) == gen(the_d(), the_n(), before, bloom, fake);
                lemma_bstep(the_d(), the_n(), p0, steps, BStep::Gen { bloom, fake });
                steps = steps.push(BStep::Gen { bloom, fake });
            }
            match r {
                None => { break; }
                Some(msg) => {
                    let mh = emsg_heads(&msg);
                    let follow_up = heads_ne(&mh, &heads);
                    let ghost msgs_before = Seq::new(messages@.len(), |i: int| messages@[i].view());
                    let ghost pm = aps(self.sync_state, *doc);
                    let ghost mv = msg.view();
                    messages.push(msg);
                    proof { assert(Seq::new(messages@.len(), |i: int| messages@[i].view()) =~= msgs_before.push(mv)); }
                    if follow_up {
                        proof { lemma_gen_followup(the_d(), the_n(), before, aps(self.sync_state, *doc), Some(mv), vset(heads@)); assert(aps(self.sync_state, *doc).needs_reset == self.sync_state.e.needs_reset); }
                        let mh2 = vec_copy(&mh);
                        self.sync_state.e.last_sent_heads = mh2;
                        proof {
                            lemma_bstep(the_d(), the_n(), p0, steps, BStep::Patch { h: vset(mh@) });
                            steps = steps.push(BStep::Patch { h: vset(mh@) });
                            assert(aps(self.sync_state, *doc) == Peer { last_sent_heads: vset(mh@), ..pm });
                        }
                    }
                    if !follow_up { break; }
                }
            }
        }
        proof { assert(batch_conf(the_d(), the_n(), p0, aps(self.sync_state, *doc), Seq::new(messages@.len(), |i: int| messages@[i].view()))); }
        messages
    }
}
}

// =====================================================================================
// Part 13: link and safety theorem.
// =====================================================================================
verus! {
pub open spec fn sfold(d: Deps, n: int, fw: FW, steps: Seq<SStep>) -> FW decreases steps.len() {
    if steps.len() == 0 { fw } else { sapply(d, n, sfold(d, n, fw, steps.drop_last()), steps.last()) }
}
pub open spec fn sok(d: Deps, n: int, fw: FW, steps: Seq<SStep>) -> bool decreases steps.len() {
    if steps.len() == 0 { true } else { sok(d, n, fw, steps.drop_last()) && sguard(d, n, sfold(d, n, fw, steps.drop_last()), steps.last()) }
}
pub open spec fn to_s(who: int, b: BStep) -> SStep {
    match b { BStep::Gen { bloom, fake } => SStep::Gen { who, bloom, fake }, BStep::Patch { h } => SStep::Patch { who, h } }
}
pub open spec fn pre(fw: FW, who: int, p: Peer) -> bool { (who == 0 || who == 1) && fw.peers.len() == 2 && fw.q.len() == 2 && fw.peers[who] == p }

// a generate batch (as proved for PDC::generate_sync_messages) is a sequence of FIFO session steps
pub proof fn lemma_batch_is_session(d: Deps, n: int, who: int, fw: FW, p0: Peer, steps: Seq<BStep>)
    requires pre(fw, who, p0), bok(d, n, p0, steps),
    ensures ({ let ss = Seq::new(steps.len(), |i: int| to_s(who, steps[i]));
        sok(d, n, fw, ss) && sfold(d, n, fw, ss).peers == fw.peers.update(who, brun(d, n, p0, steps).0)
        && sfold(d, n, fw, ss).q == fw.q.update(who, fw.q[who] + brun(d, n, p0, steps).1) }),
    decreases steps.len(),
{
    let ss = Seq::new(steps.len(), |i: int| to_s(who, steps[i]));
    if steps.len() > 0 {
        let sh = steps.drop_last();
        lemma_batch_is_session(d, n, who, fw, p0, sh);
        let ssh = Seq::new(sh.len(), |i: int| to_s(who, sh[i]));
        assert(ss.drop_last() =~= ssh);
        assert(ss.last() == to_s(who, steps.last()));
        let f = sfold(d, n, fw, ssh);
        let pm = brun(d, n, p0, sh);
        assert(f.peers[who] == pm.0);
        assert(sfold(d, n, fw, ss) == sapply(d, n, f, ss.last()));
        match steps.last() {
            BStep::Gen { bloom, fake } => {
                let r = gen(d, n, pm.0, bloom, fake);
                assert(sapply(d, n, f, ss.last()).peers =~= fw.peers.update(who, r.0));
                match r.1 {
                    Some(m) => { assert(sapply(d, n, f, ss.last()).q =~= fw.q.update(who, fw.q[who] + pm.1.push(m)));
                                 assert((fw.q[who] + pm.1).push(m) =~= fw.q[who] + pm.1.push(m)); }
                    None => { assert(sapply(d, n, f, ss.last()).q =~= fw.q.update(who, fw.q[who] + pm.1)); }
                }
            }
            BStep::Patch { h } => {
                assert(sapply(d, n, f, ss.last()).peers =~= fw.peers.update(who, Peer { last_sent_heads: h, ..pm.0 }));
            }
        }
    } else {
        assert(ss =~= Seq::<SStep>::empty());
        assert(fw.peers.update(who, p0) =~= fw.peers);
        assert(fw.q.update(who, fw.q[who] + Seq::<Msg>::empty()) =~= fw.q);
    }
}

pub open spec fn sreach(d: Deps, n: int, fw: FW, k: nat) -> bool decreases k {
    if k == 0 { s_init(fw, d, n) } else { exists|fw0: FW, st: SStep| sreach(d, n, fw0, (k - 1) as nat) && snext(d, n, fw0, st, fw) }
}
// connection start: both sides have a fresh State, queues empty, documents arbitrary closed and bounded
pub open spec fn s_init(fw: FW, d: Deps, n: int) -> bool {
    fw.peers.len() == 2 && fw.q.len() == 2 && fw.q[0].len() == 0 && fw.q[1].len() == 0
    && (forall|i: int| 0 <= i < 2 ==> (#[trigger] fw.peers[i] == fresh(fw.peers[i], false) && fw.peers[i].queue == ISet::<int>::empty()
         && closed(d, fw.peers[i].doc) && bounded(fw.peers[i].doc, n)))
}
proof fn lemma_sinit(d: Deps, n: int, fw: FW)
    requires s_init(fw, d, n), wf(d, n), ensures sinv(d, n, abs_w(fw)),
{
    let w = abs_w(fw);
    assert(w.net.len() == 2);
    assert forall|i: int| 0 <= i < 2 implies w.net[i] == ISet::<Msg>::empty() by {
        assert(fw.q[i] =~= Seq::<Msg>::empty()); assert(w.net[i] =~= ISet::<Msg>::empty());
    }
    assert forall|i: int| 0 <= i < 2 implies peer_inv(d, n, w, i) && xinv_p(d, n, w, i) by {
        let p = w.peers[i];
        assert(p.their_heads == None::<ISet<int>>);
        assert(p.queue.subset_of(w.peers[1 - i].doc)); assert(bounded(p.queue, n));
        assert(p.shared_heads.subset_of(w.peers[1 - i].doc));
    }
}
pub proof fn lemma_sreach_sinv(d: Deps, n: int, fw: FW, k: nat)
    requires wf(d, n), sreach(d, n, fw, k), ensures sinv(d, n, abs_w(fw)), decreases k,
{
    if k == 0 { lemma_sinit(d, n, fw); } else {
        reveal_with_fuel(sreach, 2);
        let (fw0, st) = choose|fw0: FW, st: SStep| sreach(d, n, fw0, (k - 1) as nat) && snext(d, n, fw0, st, fw);
        lemma_sreach_sinv(d, n, fw0, (k - 1) as nat);
        lemma_sstep(d, n, fw0, st, fw);
    }
}
// SAFETY of the samod session: whatever the interleaving of FIFO deliveries, Gen/Patch batches, dropped/errored
// messages, one-sided resets (reset_sync_state / prepare_request / share-policy re-grant) and reconnects,
// if both peers' generate_sync_message would return None via heads_equal, the documents are equal.
pub proof fn theorem_samod_safety(d: Deps, n: int, fw: FW, k: nat)
    requires wf(d, n), sreach(d, n, fw, k),
        report_in_sync(d, n, fw.peers[0]), report_in_sync(d, n, fw.peers[1]),
    ensures fw.peers[0].doc == fw.peers[1].doc,
{
    lemma_sreach_sinv(d, n, fw, k);
    let w = abs_w(fw);
    let a = w.peers[0]; let b = w.peers[1];
    let ta = choose|t: ISet<int>| closed(d, t) && bounded(t, n) && t.subset_of(b.doc) && heads(d, t) == heads(d, a.doc);
    let tb = choose|t: ISet<int>| closed(d, t) && bounded(t, n) && t.subset_of(a.doc) && heads(d, t) == heads(d, b.doc);
    lemma_heads_determine(d, n, a.doc, ta);
    lemma_heads_determine(d, n, b.doc, tb);
    assert(a.doc =~= b.doc);
}
}

verus! {
// CONDITIONAL liveness (samod does NOT implement the Timeout step, so this is about a samod + timeout-fix driver):
// from ANY session world satisfying the invariants (including worlds that are stuck forever under plain automerge sync),
// a Reconnect followed by a run of the fixed protocol with infinitely-often 4 loss-free rounds ends with equal documents.
pub proof fn theorem_reconnect_then_fixed_live(d: Deps, n: int, fw: FW,
    ws: spec_fn(nat) -> World, isr: spec_fn(nat) -> bool, rps: spec_fn(nat) -> RP, sts: spec_fn(nat) -> Step)
    requires wf(d, n), sinv(d, n, abs_w(fw)), ws(0) == abs_w(sapply(d, n, fw, SStep::Reconnect)),
        grun_ok(d, n, ws, isr, rps, sts), gfair(isr, rps),
    ensures exists|K: nat| #![trigger ws(K)] ws(K).peers[0].doc == ws(K).peers[1].doc,
{
    lemma_sstep(d, n, fw, SStep::Reconnect, sapply(d, n, fw, SStep::Reconnect));
    lemma_glive_from(d, n, ws, isr, rps, sts, phi(n, ws(0)), 0);
}
}
// =====================================================================================
// Part 15 (oakam1_gaps/net): the opt-in with_sync_timeout path.
//  (a) conformance: copies of State::on_timeout and PDC::on_sync_timeout (+ the actor's timeout step =
//      on_sync_timeout then generate_sync_messages) are proved equal to the model's Timeout step followed by a Gen/Patch batch.
//  (b) liveness of the samod session with timeouts under fair loss, stated over FIFO session steps.
// =====================================================================================
verus! {
impl ES {
    // original: automerge/src/sync/state.rs  State::on_timeout   (fork patch, opt-in)
    pub fn on_timeout(&mut self)
        ensures
            forall|doc: ISet<int>, queue: ISet<int>| abs(final(self).e, doc, queue) == tmo(abs(old(self).e, doc, queue)),
            final(self).read_only == old(self).read_only,
    {
        self.e.sent_hashes.clear();
        self.e.in_flight = false;
        proof {
            assert forall|doc: ISet<int>, queue: ISet<int>| abs(final(self).e, doc, queue) == tmo(abs(old(self).e, doc, queue)) by {
                assert(vset(self.e.sent_hashes@) =~= ISet::<int>::empty());
            }
        }
    }
}
impl PDC {
    // original: peer_doc_connection.rs on_sync_timeout (fork commit ff3ff7c)
    pub fn on_sync_timeout(&mut self)
        ensures
            forall|doc: ISet<int>, queue: ISet<int>| abs(final(self).sync_state.e, doc, queue) == tmo(abs(old(self).sync_state.e, doc, queue)),
            final(self).sync_state.read_only == old(self).sync_state.read_only,
            final(self).can_write == old(self).can_write, final(self).exchanged == old(self).exchanged,
    {
        self.sync_state.on_timeout();
    }
    // The actor's SyncTimeout handling for one connection (document_actor.rs ActorInput::SyncTimeout, then step() ->
    // generate_sync_messages): on_sync_timeout, then the generate batch.
    // CHANGE C10: the loop over connections is per connection; step()'s other work is not modelled.
    pub fn timeout_tick(&mut self, doc: &ADoc) -> (messages: Vec<EMsg>)
        requires !old(self).sync_state.read_only,
        ensures !final(self).sync_state.read_only,
            batch_conf(the_d(), the_n(), tmo(aps(old(self).sync_state, *doc)), aps(final(self).sync_state, *doc),
                       Seq::new(messages@.len(), |i: int| messages@[i].view())),
    {
        self.on_sync_timeout();
        proof { assert(aps(self.sync_state, *doc) == tmo(aps(old(self).sync_state, *doc))); }
        self.generate_sync_messages(doc)
    }
}
// the tick (Timeout, then a batch) is a sequence of FIFO session steps
pub proof fn lemma_tick_is_session(d: Deps, n: int, who: int, fw: FW, p0: Peer, steps: Seq<BStep>)
    requires pre(fw, who, p0), bok(d, n, tmo(p0), steps),
    ensures ({
        let f1 = sapply(d, n, fw, SStep::Timeout { who });
        let ss = Seq::new(steps.len(), |i: int| to_s(who, steps[i]));
        sguard(d, n, fw, SStep::Timeout { who }) && sok(d, n, f1, ss)
        && sfold(d, n, f1, ss).peers == fw.peers.update(who, brun(d, n, tmo(p0), steps).0)
        && sfold(d, n, f1, ss).q == fw.q.update(who, fw.q[who] + brun(d, n, tmo(p0), steps).1) }),
{
    let f1 = sapply(d, n, fw, SStep::Timeout { who });
    assert(f1.peers == fw.peers.update(who, tmo(p0)));
    assert(f1.q == fw.q);
    assert(pre(f1, who, tmo(p0)));
    lemma_batch_is_session(d, n, who, f1, tmo(p0), steps);
    assert(fw.peers.update(who, tmo(p0)).update(who, brun(d, n, tmo(p0), steps).0) =~= fw.peers.update(who, brun(d, n, tmo(p0), steps).0));
}

// ---------- FIFO lock-step round (timeout-driven), starting from empty queues ----------
pub open spec fn s5(rp: RP) -> SStep {
    if rp.lossa { SStep::DropRecv { who: 1, touch: false, clear: false } } else { SStep::Recv { who: 1, s2: rp.s2b } }
}
pub open spec fn s6(rp: RP) -> SStep {
    if rp.lossb { SStep::DropRecv { who: 0, touch: false, clear: false } } else { SStep::Recv { who: 0, s2: rp.s2a } }
}
pub open spec fn fr1(d: Deps, n: int, fw: FW) -> FW { sapply(d, n, fw, SStep::Timeout { who: 0 }) }
pub open spec fn fr2(d: Deps, n: int, fw: FW) -> FW { sapply(d, n, fr1(d, n, fw), SStep::Timeout { who: 1 }) }
pub open spec fn fr3(d: Deps, n: int, fw: FW, rp: RP) -> FW { sapply(d, n, fr2(d, n, fw), SStep::Gen { who: 0, bloom: rp.ba, fake: rp.fa }) }
pub open spec fn fr4(d: Deps, n: int, fw: FW, rp: RP) -> FW { sapply(d, n, fr3(d, n, fw, rp), SStep::Gen { who: 1, bloom: rp.bb, fake: rp.fb }) }
pub open spec fn fr5(d: Deps, n: int, fw: FW, rp: RP) -> FW {
    if fr4(d, n, fw, rp).q[0].len() > 0 { sapply(d, n, fr4(d, n, fw, rp), s5(rp)) } else { fr4(d, n, fw, rp) }
}
pub open spec fn fr6(d: Deps, n: int, fw: FW, rp: RP) -> FW {
    if fr5(d, n, fw, rp).q[1].len() > 0 { sapply(d, n, fr5(d, n, fw, rp), s6(rp)) } else { fr5(d, n, fw, rp) }
}
pub open spec fn fvalid(d: Deps, n: int, fw: FW, rp: RP) -> bool {
    sguard(d, n, fw, SStep::Timeout { who: 0 })
    && sguard(d, n, fr1(d, n, fw), SStep::Timeout { who: 1 })
    && sguard(d, n, fr2(d, n, fw), SStep::Gen { who: 0, bloom: rp.ba, fake: rp.fa })
    && sguard(d, n, fr3(d, n, fw, rp), SStep::Gen { who: 1, bloom: rp.bb, fake: rp.fb })
    && (fr4(d, n, fw, rp).q[0].len() > 0 ==> sguard(d, n, fr4(d, n, fw, rp), s5(rp)))
    && (fr5(d, n, fw, rp).q[1].len() > 0 ==> sguard(d, n, fr5(d, n, fw, rp), s6(rp)))
}
pub open spec fn q_empty(fw: FW) -> bool { fw.peers.len() == 2 && fw.q.len() == 2 && fw.q[0].len() == 0 && fw.q[1].len() == 0 }

// the FIFO round, started from empty queues, is exactly the model round rw6 (on the set abstraction)
proof fn lemma_fround_abs(d: Deps, n: int, fw: FW, rp: RP)
    requires wf(d, n), q_empty(fw),
    ensures abs_w(fr6(d, n, fw, rp)) == rw6(d, n, abs_w(fw), rp),
        fr4(d, n, fw, rp).q[0].len() > 0 <==> msg_a(d, n, abs_w(fw), rp) is Some,
        fr4(d, n, fw, rp).q[0].len() > 0 ==> fr4(d, n, fw, rp).q[0][0] == msg_a(d, n, abs_w(fw), rp).unwrap(),
        fr5(d, n, fw, rp).q[1].len() > 0 <==> msg_b(d, n, abs_w(fw), rp) is Some,
        fr5(d, n, fw, rp).q[1].len() > 0 ==> fr5(d, n, fw, rp).q[1][0] == msg_b(d, n, abs_w(fw), rp).unwrap(),
        abs_w(fr4(d, n, fw, rp)) == rw4(d, n, abs_w(fw), rp), abs_w(fr5(d, n, fw, rp)) == rw5(d, n, abs_w(fw), rp),
        abs_w(fr3(d, n, fw, rp)) == rw3(d, n, abs_w(fw), rp), abs_w(fr2(d, n, fw)) == rw2(d, n, abs_w(fw)), abs_w(fr1(d, n, fw)) == rw1(d, n, abs_w(fw)),
{
    let w = abs_w(fw);
    let f1 = fr1(d, n, fw); let f2 = fr2(d, n, fw); let f3 = fr3(d, n, fw, rp); let f4 = fr4(d, n, fw, rp);
    let f5 = fr5(d, n, fw, rp); let f6 = fr6(d, n, fw, rp);
    assert(f1.q == fw.q && f2.q == fw.q && f1.peers.len() == 2 && f2.peers.len() == 2);
    assert(abs_w(f1) == rw1(d, n, w)) by { assert(abs_w(f1).peers =~= rw1(d, n, w).peers); assert(abs_w(f1).net =~= rw1(d, n, w).net); }
    assert(abs_w(f2) == rw2(d, n, w)) by { assert(abs_w(f2).peers =~= rw2(d, n, w).peers); assert(abs_w(f2).net =~= rw2(d, n, w).net); }
    // Gen A
    let ra = gen(d, n, f2.peers[0], rp.ba, rp.fa);
    assert(f3.peers == f2.peers.update(0, ra.0));
    assert(abs_w(f3) == rw3(d, n, w, rp)) by {
        assert(abs_w(f3).peers =~= rw3(d, n, w, rp).peers);
        assert(abs_w(f3).net.len() == 2);
        assert forall|i: int| 0 <= i < 2 implies abs_w(f3).net[i] =~= rw3(d, n, w, rp).net[i] by {
            if let Some(m) = ra.1 { if i == 0 { lemma_qset_push(f2.q[0], m); assert(f3.q[0] == f2.q[0].push(m)); } }
        }
        assert(abs_w(f3).net =~= rw3(d, n, w, rp).net);
    }
    let rb = gen(d, n, f3.peers[1], rp.bb, rp.fb);
    assert(abs_w(f4) == rw4(d, n, w, rp)) by {
        assert(abs_w(f4).peers =~= rw4(d, n, w, rp).peers);
        assert forall|i: int| 0 <= i < 2 implies abs_w(f4).net[i] =~= rw4(d, n, w, rp).net[i] by {
            if let Some(m) = rb.1 { if i == 1 { lemma_qset_push(f3.q[1], m); assert(f4.q[1] == f3.q[1].push(m)); } }
        }
        assert(abs_w(f4).net =~= rw4(d, n, w, rp).net);
    }
    assert(msg_a(d, n, w, rp) == ra.1);
    assert(msg_b(d, n, w, rp) == rb.1);
    assert(f4.q[0] == match ra.1 { Some(m) => seq![m], None => Seq::<Msg>::empty() });
    // A's message
    assert(abs_w(f5) == rw5(d, n, w, rp)) by {
        match ra.1 {
            Some(m) => {
                assert(f4.q[0].len() > 0);
                assert(f4.q[0][0] == m);
                let st = st5(rp, m);
                let w4 = abs_w(f4);
                assert(f5 == sapply(d, n, f4, s5(rp)));
                if rp.lossa {
                    assert(f5.peers == f4.peers);
                    assert(f5.q[0] =~= Seq::<Msg>::empty());
                    assert(abs_w(f5).net[0] =~= rw5(d, n, w, rp).net[0]);
                } else {
                    assert(f5.q[0] =~= Seq::<Msg>::empty());
                    assert(abs_w(f5).net[0] =~= rw5(d, n, w, rp).net[0]);
                }
                assert(abs_w(f5).peers =~= rw5(d, n, w, rp).peers);
                assert(abs_w(f5).net =~= rw5(d, n, w, rp).net);
            }
            None => { assert(f5 == f4); }
        }
    }
    assert(f5.q.len() == 2);
    assert(f5.q[1] == f4.q[1]);
    assert(f4.q[1] == match rb.1 { Some(m) => seq![m], None => Seq::<Msg>::empty() });
    assert(abs_w(f6) == rw6(d, n, w, rp)) by {
        match rb.1 {
            Some(m) => {
                assert(f5.q[1].len() > 0 && f5.q[1][0] == m);
                assert(f6 == sapply(d, n, f5, s6(rp)));
                assert(f6.q[1] =~= Seq::<Msg>::empty());
                assert(f6.q[0] == f5.q[0]);
                assert(abs_w(f6).peers =~= rw6(d, n, w, rp).peers);
                assert(qset(f5.q[1]) =~= abs_w(f5).net[1]);
                assert(abs_w(f6).net[0] =~= rw6(d, n, w, rp).net[0]);
                assert(abs_w(f6).net[1] =~= rw6(d, n, w, rp).net[1]);
                assert(abs_w(f6).net =~= rw6(d, n, w, rp).net);
            }
            None => { assert(f6 == f5); }
        }
    }
}

proof fn lemma_fround(d: Deps, n: int, fw: FW, rp: RP)
    requires wf(d, n), q_empty(fw), fvalid(d, n, fw, rp),
    ensures rvalid(d, n, abs_w(fw), rp), abs_w(fr6(d, n, fw, rp)) == rw6(d, n, abs_w(fw), rp),
{
    lemma_fround_abs(d, n, fw, rp);
    let w = abs_w(fw);
    let f4 = fr4(d, n, fw, rp); let f5 = fr5(d, n, fw, rp);
    match msg_a(d, n, w, rp) { Some(m) => { assert(f4.q[0].len() > 0); assert(sguard(d, n, f4, s5(rp)));
                               assert(guard(d, n, abs_w(f4), st5(rp, m))); } None => {} }
    match msg_b(d, n, w, rp) { Some(m) => { assert(f5.q[1].len() > 0); assert(sguard(d, n, f5, s6(rp)));
                               assert(guard(d, n, abs_w(f5), st6(rp, m))); } None => {} }
}
// non-vacuity: from drained queues a loss-free valid FIFO round exists (from the model's lemma_round_exists)
pub proof fn lemma_fround_exists(d: Deps, n: int, fw: FW)
    requires wf(d, n), q_empty(fw), sinv(d, n, abs_w(fw)),
    ensures exists|rp: RP| fvalid(d, n, fw, rp) && good(rp),
{
    lemma_round_exists(d, n, abs_w(fw));
    let rp = choose|rp: RP| rvalid(d, n, abs_w(fw), rp) && good(rp);
    lemma_fround_abs(d, n, fw, rp);
    let w = abs_w(fw);
    let f4 = fr4(d, n, fw, rp); let f5 = fr5(d, n, fw, rp);
    assert(f4.peers.len() == 2);
    assert(fvalid(d, n, fw, rp)) by {
        match msg_a(d, n, w, rp) { Some(m) => { assert(f4.q[0].len() > 0); assert(guard(d, n, abs_w(f4), st5(rp, m)));
                                   assert(f4.q[0][0] == m); assert(sguard(d, n, f4, s5(rp))); } None => { assert(f4.q[0].len() == 0); } }
        match msg_b(d, n, w, rp) { Some(m) => { assert(f5.q[1].len() > 0); assert(guard(d, n, abs_w(f5), st6(rp, m)));
                                   assert(f5.q[1][0] == m); assert(sguard(d, n, f5, s6(rp))); } None => { assert(f5.q[1].len() == 0); } }
    }
}

// ---------- liveness of samod + with_sync_timeout over FIFO session runs ----------
// A block is either a timeout-driven FIFO round started from empty queues (isr), or ONE arbitrary non-Edit session step
// (a FIFO delivery, a Gen, a Patch, a silent DropRecv, a one-sided Fresh, a Reconnect, a Timeout) in any order.
pub open spec fn fblk_ok(d: Deps, n: int, fw: FW, isr: bool, rp: RP, st: SStep, fw2: FW) -> bool {
    if isr { q_empty(fw) && fvalid(d, n, fw, rp) && fw2 == fr6(d, n, fw, rp) } else { snext(d, n, fw, st, fw2) && !(st is Edit) }
}
pub open spec fn frun_ok(d: Deps, n: int, fws: spec_fn(nat) -> FW, isr: spec_fn(nat) -> bool, rps: spec_fn(nat) -> RP, sts: spec_fn(nat) -> SStep) -> bool {
    forall|k: nat| #![trigger rps(k)] fblk_ok(d, n, fws(k), isr(k), rps(k), sts(k), fws((k + 1) as nat))
}
proof fn lemma_fblk(d: Deps, n: int, fw: FW, isr: bool, rp: RP, st: SStep, fw2: FW)
    requires wf(d, n), sinv(d, n, abs_w(fw)), fblk_ok(d, n, fw, isr, rp, st, fw2),
    ensures sinv(d, n, abs_w(fw2)), rel(abs_w(fw), abs_w(fw2)),
{
    if isr {
        lemma_fround(d, n, fw, rp);
        lemma_round(d, n, abs_w(fw), rp);
    } else { lemma_sstep(d, n, fw, st, fw2); }
}
proof fn lemma_frun_sinv(d: Deps, n: int, fws: spec_fn(nat) -> FW, isr: spec_fn(nat) -> bool, rps: spec_fn(nat) -> RP, sts: spec_fn(nat) -> SStep, k: nat)
    requires wf(d, n), sinv(d, n, abs_w(fws(0))), frun_ok(d, n, fws, isr, rps, sts), ensures sinv(d, n, abs_w(fws(k))), decreases k,
{
    if k > 0 {
        let j = (k - 1) as nat;
        lemma_frun_sinv(d, n, fws, isr, rps, sts, j);
        let _ = rps(j);
        lemma_fblk(d, n, fws(j), isr(j), rps(j), sts(j), fws(k));
    }
}
proof fn lemma_frun_rel(d: Deps, n: int, fws: spec_fn(nat) -> FW, isr: spec_fn(nat) -> bool, rps: spec_fn(nat) -> RP, sts: spec_fn(nat) -> SStep, i: nat, j: nat)
    requires wf(d, n), sinv(d, n, abs_w(fws(0))), frun_ok(d, n, fws, isr, rps, sts), i <= j,
    ensures rel(abs_w(fws(i)), abs_w(fws(j))), abs_w(fws(i)).peers.len() == 2, abs_w(fws(j)).peers.len() == 2, decreases j - i,
{
    lemma_frun_sinv(d, n, fws, isr, rps, sts, i);
    lemma_frun_sinv(d, n, fws, isr, rps, sts, j);
    assert(inv(d, n, abs_w(fws(i))) && inv(d, n, abs_w(fws(j))));
    if i < j {
        let p = (j - 1) as nat;
        lemma_frun_rel(d, n, fws, isr, rps, sts, i, p);
        lemma_frun_sinv(d, n, fws, isr, rps, sts, p);
        let _ = rps(p);
        lemma_fblk(d, n, fws(p), isr(p), rps(p), sts(p), fws(j));
        lemma_rel_trans(abs_w(fws(i)), abs_w(fws(p)), abs_w(fws(j)));
    } else { lemma_rel_refl(abs_w(fws(i))); }
}
proof fn lemma_fround_at(d: Deps, n: int, fws: spec_fn(nat) -> FW, isr: spec_fn(nat) -> bool, rps: spec_fn(nat) -> RP, sts: spec_fn(nat) -> SStep, k: nat)
    requires wf(d, n), frun_ok(d, n, fws, isr, rps, sts), isr(k),
    ensures rvalid(d, n, abs_w(fws(k)), rps(k)), abs_w(fws((k + 1) as nat)) == rw6(d, n, abs_w(fws(k)), rps(k)),
{
    let _ = rps(k);
    lemma_fround(d, n, fws(k), rps(k));
}
proof fn lemma_flive_from(d: Deps, n: int, fws: spec_fn(nat) -> FW, isr: spec_fn(nat) -> bool, rps: spec_fn(nat) -> RP, sts: spec_fn(nat) -> SStep, v: nat, m: nat)
    requires wf(d, n), sinv(d, n, abs_w(fws(0))), frun_ok(d, n, fws, isr, rps, sts), gfair(isr, rps), phi(n, abs_w(fws(m))) <= v,
    ensures exists|K: nat| #![trigger fws(K)] K >= m && fws(K).peers[0].doc == fws(K).peers[1].doc,
    decreases v,
{
    assert(gwin4(isr, rps, m));
    let k = choose|k: nat| #![trigger rps(k)] k >= m && gr(isr, rps, k) && gr(isr, rps, (k + 1) as nat) && gr(isr, rps, (k + 2) as nat) && gr(isr, rps, (k + 3) as nat);
    lemma_frun_rel(d, n, fws, isr, rps, sts, m, k);
    lemma_phi_le(n, abs_w(fws(m)), abs_w(fws(k)));
    lemma_frun_sinv(d, n, fws, isr, rps, sts, k);
    let w0 = abs_w(fws(k));
    if phi(n, w0) == 0 {
        lemma_phi_zero(d, n, w0);
        assert(fws(k).peers[0].doc == fws(k).peers[1].doc);
    } else {
        let a = if cnt(gset(w0, 0), n as nat) > 0 { 0int } else { 1int };
        if cnt(gset(w0, 0), n as nat) == 0 && cnt(gset(w0, 1), n as nat) == 0 {
            cnt_mono(rset(w0, 0), gset(w0, 0), n as nat); cnt_mono(rset(w0, 1), gset(w0, 1), n as nat);
            assert(false);
        }
        cnt_pos(gset(w0, a), n as nat);
        assert(!w0.peers[1 - a].doc.subset_of(w0.peers[a].doc));
        let k1 = (k + 1) as nat; let k2 = (k + 2) as nat; let k3 = (k + 3) as nat;
        lemma_fround_at(d, n, fws, isr, rps, sts, k); lemma_fround_at(d, n, fws, isr, rps, sts, k1);
        lemma_fround_at(d, n, fws, isr, rps, sts, k2); lemma_fround_at(d, n, fws, isr, rps, sts, k3);
        lemma_window(d, n, w0, rps(k), rps(k1), rps(k2), rps(k3), a);
        lemma_flive_from(d, n, fws, isr, rps, sts, (v - 1) as nat, (k + 4) as nat);
    }
}
// THEOREM (samod + with_sync_timeout, fair loss): start from ANY session world satisfying the invariants (any reachable
// session state, including ones that are stuck forever without the timeout). Every block is a timeout-driven FIFO round
// (started from drained queues) or one arbitrary non-Edit session step. If infinitely often four consecutive rounds
// lose no message, then the documents become equal.
pub proof fn theorem_samod_timeout_live(d: Deps, n: int, fw0: FW, k0: nat,
    fws: spec_fn(nat) -> FW, isr: spec_fn(nat) -> bool, rps: spec_fn(nat) -> RP, sts: spec_fn(nat) -> SStep)
    requires wf(d, n), sreach(d, n, fw0, k0), fws(0) == fw0, frun_ok(d, n, fws, isr, rps, sts), gfair(isr, rps),
    ensures exists|K: nat| #![trigger fws(K)] fws(K).peers[0].doc == fws(K).peers[1].doc,
{
    lemma_sreach_sinv(d, n, fw0, k0);
    lemma_flive_from(d, n, fws, isr, rps, sts, phi(n, abs_w(fws(0))), 0);
}
// THEOREM (stability): once equal, the documents stay equal under any later blocks.
pub proof fn theorem_samod_timeout_stays_equal(d: Deps, n: int, fws: spec_fn(nat) -> FW, isr: spec_fn(nat) -> bool, rps: spec_fn(nat) -> RP, sts: spec_fn(nat) -> SStep, i: nat, j: nat)
    requires wf(d, n), sinv(d, n, abs_w(fws(0))), frun_ok(d, n, fws, isr, rps, sts), i <= j, fws(i).peers[0].doc == fws(i).peers[1].doc,
    ensures fws(j).peers[0].doc == fws(j).peers[1].doc,
{
    lemma_frun_rel(d, n, fws, isr, rps, sts, i, j);
    let w = abs_w(fws(i)); let w2 = abs_w(fws(j));
    assert(rel_i(w, w2, 0) && rel_i(w, w2, 1));
    assert(w2.peers[0].doc =~= w2.peers[1].doc) by {
        assert forall|x: int| w2.peers[0].doc.contains(x) implies w2.peers[1].doc.contains(x) by {
            assert(w.peers[0].doc.union(w.peers[1].doc).contains(x)); assert(w.peers[1].doc.contains(x));
        }
        assert forall|x: int| w2.peers[1].doc.contains(x) implies w2.peers[0].doc.contains(x) by {
            assert(w.peers[1].doc.union(w.peers[0].doc).contains(x)); assert(w.peers[0].doc.contains(x));
        }
    }
}
}
// =====================================================================================
// Part 16 (oakam1_gaps/net): samod AS WRITTEN (no timeout) over the transport it assumes.
// Transport: reliable, in-order FIFO per direction, no loss, no duplication. Eager generation: after every received
// message the receiver generates (macro step MS = Recv then Gen), and both sides generate once at connection start.
// No Edit, no Fresh, no DropRecv, no Patch (Patch only follows the needs_reset fallback, which never arises without Fresh).
// =====================================================================================
verus! {
pub open spec fn quiet(d: Deps, n: int, p: Peer) -> bool {
    p.last_sent_heads == heads(d, p.doc) && p.have_responded
    && ((p.their_heads == Some(heads(d, p.doc)) && send_set(d, n, p) == ISet::<int>::empty()) || p.in_flight)
}
// J: an in-flight peer's latest message is last in its queue, or already received by the other side
pub open spec fn jinv(d: Deps, fw: FW, y: int) -> bool {
    fw.peers[y].in_flight ==> (
        (fw.q[y].len() > 0 ==> fw.q[y].last().heads == heads(d, fw.peers[y].doc))
        && (fw.q[y].len() == 0 ==> fw.peers[1 - y].their_heads == Some(heads(d, fw.peers[y].doc))))
}
pub open spec fn einv(d: Deps, n: int, fw: FW) -> bool {
    fw.peers.len() == 2 && fw.q.len() == 2 && sinv(d, n, abs_w(fw))
    && (forall|i: int| 0 <= i < 2 ==> !(#[trigger] fw.peers[i]).needs_reset && quiet(d, n, fw.peers[i]) && jinv(d, fw, i))
    && (fw.peers[0].in_flight && fw.peers[1].in_flight ==> fw.q[0].len() > 0 || fw.q[1].len() > 0)
}
// macro step: who receives the head of the other queue (any drain s2) and generates (any admissible bloom)
pub open spec fn ms1(d: Deps, n: int, fw: FW, who: int, s2: ISet<int>) -> FW { sapply(d, n, fw, SStep::Recv { who, s2 }) }
pub open spec fn ms(d: Deps, n: int, fw: FW, who: int, s2: ISet<int>, bloom: ISet<int>) -> FW {
    sapply(d, n, ms1(d, n, fw, who, s2), SStep::Gen { who, bloom, fake: false })
}
pub open spec fn msok(d: Deps, n: int, fw: FW, who: int, s2: ISet<int>, bloom: ISet<int>) -> bool {
    sguard(d, n, fw, SStep::Recv { who, s2 }) && sguard(d, n, ms1(d, n, fw, who, s2), SStep::Gen { who, bloom, fake: false })
}
pub open spec fn gi1(d: Deps, n: int, fw: FW, ba: ISet<int>) -> FW { sapply(d, n, fw, SStep::Gen { who: 0, bloom: ba, fake: false }) }
pub open spec fn ginit(d: Deps, n: int, fw: FW, ba: ISet<int>, bb: ISet<int>) -> FW {
    sapply(d, n, gi1(d, n, fw, ba), SStep::Gen { who: 1, bloom: bb, fake: false })
}
pub open spec fn ginit_ok(d: Deps, n: int, fw: FW, ba: ISet<int>, bb: ISet<int>) -> bool {
    sguard(d, n, fw, SStep::Gen { who: 0, bloom: ba, fake: false }) && sguard(d, n, gi1(d, n, fw, ba), SStep::Gen { who: 1, bloom: bb, fake: false })
}

// generate on a peer that is not in reset: quiet afterwards; message heads are the document heads
proof fn lemma_gen_quiet(d: Deps, n: int, p: Peer, bloom: ISet<int>)
    requires !must_reset(p), !p.needs_reset,
    ensures quiet(d, n, gen(d, n, p, bloom, false).0), gen(d, n, p, bloom, false).0.doc == p.doc,
        !gen(d, n, p, bloom, false).0.needs_reset,
        gen(d, n, p, bloom, false).0.their_heads == p.their_heads,
        (gen(d, n, p, bloom, false).1 is None) ==> gen(d, n, p, bloom, false).0 == p,
        (gen(d, n, p, bloom, false).1 is Some) ==> (gen(d, n, p, bloom, false).0.in_flight
            && gen(d, n, p, bloom, false).1.unwrap().heads == heads(d, p.doc)),
{
    lemma_sends(d, n, p, bloom);
    let r = gen(d, n, p, bloom, false);
    let oh = heads(d, p.doc);
    if r.1 is None {
        assert(r.0 == p);
        assert(p.last_sent_heads == oh && p.have_responded);
    } else {
        assert(r.0.last_sent_heads == oh && r.0.have_responded && r.0.in_flight);
    }
}

pub proof fn lemma_einit(d: Deps, n: int, fw: FW, ba: ISet<int>, bb: ISet<int>)
    requires wf(d, n), s_init(fw, d, n), ginit_ok(d, n, fw, ba, bb),
    ensures einv(d, n, ginit(d, n, fw, ba, bb)),
{
    lemma_sinit(d, n, fw);
    let f1 = gi1(d, n, fw, ba); let f2 = ginit(d, n, fw, ba, bb);
    lemma_sstep(d, n, fw, SStep::Gen { who: 0, bloom: ba, fake: false }, f1);
    lemma_sstep(d, n, f1, SStep::Gen { who: 1, bloom: bb, fake: false }, f2);
    assert(fw.peers.len() == 2 && fw.q.len() == 2);
    assert(f1.peers.len() == 2 && f1.q.len() == 2 && f2.peers.len() == 2 && f2.q.len() == 2);
    let p0 = fw.peers[0]; let p1 = fw.peers[1];
    assert(!must_reset(p0) && !must_reset(p1));
    assert(p0.needs_reset == false && p1.needs_reset == false);
    lemma_gen_quiet(d, n, p0, ba);
    lemma_gen_quiet(d, n, p1, bb);
    let r0 = gen(d, n, p0, ba, false);
    let r1 = gen(d, n, p1, bb, false);
    // fresh peers are not silent: have_responded is false, so a message is produced
    assert(r0.1 is Some && r1.1 is Some);
    assert(f1.peers[1] == p1);
    assert(f2.peers[0] == r0.0 && f2.peers[1] == r1.0);
    assert(f2.q[0] == fw.q[0].push(r0.1.unwrap()) && f2.q[1] == fw.q[1].push(r1.1.unwrap()));
    assert(f2.q[0].last() == r0.1.unwrap() && f2.q[1].last() == r1.1.unwrap());
    assert forall|i: int| 0 <= i < 2 implies !(#[trigger] f2.peers[i]).needs_reset && quiet(d, n, f2.peers[i]) && jinv(d, f2, i) by {}
}

// one macro step preserves the invariant
pub proof fn lemma_estep(d: Deps, n: int, fw: FW, who: int, s2: ISet<int>, bloom: ISet<int>)
    requires wf(d, n), einv(d, n, fw), msok(d, n, fw, who, s2, bloom),
    ensures einv(d, n, ms(d, n, fw, who, s2, bloom)), rel(abs_w(fw), abs_w(ms(d, n, fw, who, s2, bloom))),
{
    let y = 1 - who;
    let f1 = ms1(d, n, fw, who, s2); let f2 = ms(d, n, fw, who, s2, bloom);
    lemma_sstep(d, n, fw, SStep::Recv { who, s2 }, f1);
    lemma_sstep(d, n, f1, SStep::Gen { who, bloom, fake: false }, f2);
    lemma_rel_trans(abs_w(fw), abs_w(f1), abs_w(f2));
    assert(fw.q[y].len() > 0);
    let m = fw.q[y][0];
    let tl = fw.q[y].subrange(1, fw.q[y].len() as int);
    let p = fw.peers[who];
    let p1 = recv(d, n, p, m, s2);
    assert(f1.peers == fw.peers.update(who, p1));
    assert(f1.q == fw.q.update(y, tl));
    assert(f1.peers.len() == 2 && f1.q.len() == 2);
    assert(!p1.needs_reset && !p1.in_flight);
    lemma_no_reset(d, n, abs_w(f1), who);
    assert(abs_w(f1).peers[who] == p1);
    lemma_gen_quiet(d, n, p1, bloom);
    let r = gen(d, n, p1, bloom, false);
    assert(f2.peers == f1.peers.update(who, r.0));
    assert(f2.peers.len() == 2 && f2.q.len() == 2);
    assert(f2.peers[y] == fw.peers[y]);
    // m is a message of y: its heads are y's document heads when it was the last one
    assert forall|i: int| 0 <= i < 2 implies !(#[trigger] f2.peers[i]).needs_reset && quiet(d, n, f2.peers[i]) && jinv(d, f2, i) by {
        if i == who {
            match r.1 {
                Some(m2) => {
                    assert(f2.q[who] == f1.q[who].push(m2));
                    assert(f2.q[who].last() == m2);
                    assert(m2.heads == heads(d, p1.doc));
                    assert(p1.doc == r.0.doc);
                }
                None => { assert(!r.0.in_flight); }
            }
        } else {
            assert(f2.peers[i] == fw.peers[i]);
            assert(f2.q[y] == tl) by { assert(f2.q[y] == f1.q[y]); }
            if fw.peers[y].in_flight {
                assert(jinv(d, fw, y));
                if tl.len() > 0 {
                    assert(fw.q[y].len() > 0);
                    assert(fw.q[y].last().heads == heads(d, fw.peers[y].doc));
                    assert(tl.last() == fw.q[y].last());
                } else {
                    assert(fw.q[y].len() == 1);
                    assert(fw.q[y].last() == m);
                    assert(m.heads == heads(d, fw.peers[y].doc));
                    assert(r.0.their_heads == p1.their_heads);
                    assert(p1.their_heads == Some(m.heads));
                }
            }
        }
    }
    if f2.peers[0].in_flight && f2.peers[1].in_flight {
        if f2.peers[who].in_flight {
            assert(r.1 is Some);
            assert(f2.q[who].len() > 0);
        }
    }
}

// SAFETY-NET (no silent stall): in any eager FIFO run from connection start, if both queues are empty, the documents are equal.
pub proof fn lemma_quiescent_equal(d: Deps, n: int, fw: FW)
    requires wf(d, n), einv(d, n, fw), fw.q[0].len() == 0, fw.q[1].len() == 0,
    ensures fw.peers[0].doc == fw.peers[1].doc,
{
    let w = abs_w(fw);
    assert(peer_inv(d, n, w, 0) && peer_inv(d, n, w, 1));
    let p0 = fw.peers[0]; let p1 = fw.peers[1];
    assert(quiet(d, n, p0) && quiet(d, n, p1) && jinv(d, fw, 0) && jinv(d, fw, 1));
    assert(!(p0.in_flight && p1.in_flight));
    // helper: X not in flight => X.their_heads = X.oh => X.doc subset of Y.doc;  Y in flight, queue empty => X.their_heads = Y.oh
    if !p0.in_flight && !p1.in_flight {
        let t0 = choose|t: ISet<int>| closed(d, t) && bounded(t, n) && t.subset_of(p1.doc) && heads(d, t) == heads(d, p0.doc);
        let t1 = choose|t: ISet<int>| closed(d, t) && bounded(t, n) && t.subset_of(p0.doc) && heads(d, t) == heads(d, p1.doc);
        lemma_heads_determine(d, n, p0.doc, t0);
        lemma_heads_determine(d, n, p1.doc, t1);
        assert(p0.doc =~= p1.doc);
    } else {
        // exactly one in flight: x in flight, y not
        let x = if p0.in_flight { 0int } else { 1int };
        let y = 1 - x;
        let px = fw.peers[x]; let py = fw.peers[y];
        assert(px.in_flight && !py.in_flight);
        assert(py.their_heads == Some(heads(d, px.doc)));
        assert(py.their_heads == Some(heads(d, py.doc)));
        assert(peer_inv(d, n, w, x) && peer_inv(d, n, w, y));
        assert(closed(d, px.doc) && bounded(px.doc, n) && closed(d, py.doc) && bounded(py.doc, n));
        lemma_heads_determine(d, n, px.doc, py.doc);
        assert(fw.peers[0].doc == fw.peers[1].doc);
    }
}

// runs of eager FIFO steps from connection start
pub open spec fn ereach(d: Deps, n: int, fw: FW, k: nat) -> bool decreases k {
    if k == 0 {
        exists|fw0: FW, ba: ISet<int>, bb: ISet<int>| s_init(fw0, d, n) && ginit_ok(d, n, fw0, ba, bb) && fw == ginit(d, n, fw0, ba, bb)
    } else {
        exists|fw1: FW, who: int, s2: ISet<int>, bloom: ISet<int>|
            ereach(d, n, fw1, (k - 1) as nat) && msok(d, n, fw1, who, s2, bloom) && fw == ms(d, n, fw1, who, s2, bloom)
    }
}
pub proof fn lemma_ereach_einv(d: Deps, n: int, fw: FW, k: nat)
    requires wf(d, n), ereach(d, n, fw, k), ensures einv(d, n, fw), decreases k,
{
    if k == 0 {
        let (fw0, ba, bb) = choose|fw0: FW, ba: ISet<int>, bb: ISet<int>| s_init(fw0, d, n) && ginit_ok(d, n, fw0, ba, bb) && fw == ginit(d, n, fw0, ba, bb);
        lemma_einit(d, n, fw0, ba, bb);
    } else {
        reveal_with_fuel(ereach, 2);
        let (fw1, who, s2, bloom) = choose|fw1: FW, who: int, s2: ISet<int>, bloom: ISet<int>|
            ereach(d, n, fw1, (k - 1) as nat) && msok(d, n, fw1, who, s2, bloom) && fw == ms(d, n, fw1, who, s2, bloom);
        lemma_ereach_einv(d, n, fw1, (k - 1) as nat);
        lemma_estep(d, n, fw1, who, s2, bloom);
    }
}
// THEOREM (no silent stall, samod as written, no drops): in any eager FIFO run from connection start, if no message is in
// flight in either direction, the two documents are equal. Equivalently, a stall with different documents can only be an
// endless exchange of messages (a livelock), never silence.
pub proof fn theorem_eager_no_silent_stall(d: Deps, n: int, fw: FW, k: nat)
    requires wf(d, n), ereach(d, n, fw, k), fw.q[0].len() == 0, fw.q[1].len() == 0,
    ensures fw.peers[0].doc == fw.peers[1].doc,
{
    lemma_ereach_einv(d, n, fw, k);
    lemma_quiescent_equal(d, n, fw);
}
}
// =====================================================================================
// Part 17 (oakam1_gaps/net): a Verus-checked counterexample for samod as written WITH a silent drop.
// n = 2 changes without dependencies (change 0 at A, change 1 at B). Worlds and per-step lemmas are generated by
// gencx.py and every step is checked by Verus against sguard/sapply. After ONE silently dropped change-carrying message
// (DropRecv with touch=false: the decode-error site ready.rs:27-40, or a policy-denial drop that is not repaired by a
// re-grant) the peers ping-pong forever with different documents; each nonempty queue is consumed at once (fair).
// =====================================================================================
verus! {
pub open spec fn sx(a: bool, b: bool) -> ISet<int> { ISet::new(|x: int| (x == 0 && a) || (x == 1 && b)) }
// generated by scratch/gencx.py
pub open spec fn cx_d() -> Deps { |c: int| ISet::<int>::empty() }
// ---- evaluation of the model on dependency-free changes ----
proof fn cx_reach(h: ISet<int>, k: nat) ensures reach(cx_d(), h, k) =~= h, decreases k,
{
    if k > 0 {
        cx_reach(h, (k - 1) as nat);
        assert forall|x: int| reach(cx_d(), h, k).contains(x) == h.contains(x) by {
            assert(!(exists|y: int| reach(cx_d(), h, (k - 1) as nat).contains(y) && #[trigger] cx_d()(y).contains(x)));
        }
    }
}
proof fn cx_walk(s: ISet<int>, q: ISet<int>, st: ISet<int>, k: nat) ensures walk(cx_d(), s, q, st, k) =~= st.difference(s), decreases k,
{
    if k > 0 { cx_walk(s, q, st, (k - 1) as nat); }
}
pub broadcast proof fn bc_closure(n: int, h: ISet<int>)
    requires n >= 0, ensures #[trigger] closure(cx_d(), n, h) == h,
{ cx_reach(h, n as nat); assert(closure(cx_d(), n, h) =~= h); }
pub broadcast proof fn bc_heads(s: ISet<int>)
    ensures #[trigger] heads(cx_d(), s) == s,
{
    assert forall|c: int| heads(cx_d(), s).contains(c) == s.contains(c) by {
        if s.contains(c) { assert(!(exists|c2: int| s.contains(c2) && #[trigger] cx_d()(c2).contains(c))); }
    }
    assert(heads(cx_d(), s) =~= s);
}
pub broadcast proof fn bc_missing(n: int, s: ISet<int>, q: ISet<int>, st: ISet<int>)
    requires n >= 0, ensures #[trigger] missing(cx_d(), n, s, q, st) == st.difference(s).difference(q),
{ cx_walk(s, q, st, n as nat); assert(walk(cx_d(), s, q, st, n as nat) =~= st.difference(s)); }
pub broadcast proof fn sx_contains(a: bool, b: bool, x: int)
    ensures #[trigger] sx(a, b).contains(x) == ((x == 0 && a) || (x == 1 && b)), {}
pub broadcast proof fn sx_eq(a: bool, b: bool, c: bool, d: bool)
    ensures #![trigger sx(a, b), sx(c, d)] (sx(a, b) == sx(c, d)) == (a == c && b == d),
{
    if sx(a, b) == sx(c, d) { assert(sx(a, b).contains(0) == sx(c, d).contains(0)); assert(sx(a, b).contains(1) == sx(c, d).contains(1)); }
    if a == c && b == d { assert(sx(a, b) =~= sx(c, d)); }
}
pub broadcast proof fn sx_union(a: bool, b: bool, c: bool, d: bool)
    ensures #[trigger] sx(a, b).union(sx(c, d)) == sx(a || c, b || d), { assert(sx(a, b).union(sx(c, d)) =~= sx(a || c, b || d)); }
pub broadcast proof fn sx_inter(a: bool, b: bool, c: bool, d: bool)
    ensures #[trigger] sx(a, b).intersect(sx(c, d)) == sx(a && c, b && d), { assert(sx(a, b).intersect(sx(c, d)) =~= sx(a && c, b && d)); }
pub broadcast proof fn sx_diff(a: bool, b: bool, c: bool, d: bool)
    ensures #[trigger] sx(a, b).difference(sx(c, d)) == sx(a && !c, b && !d), { assert(sx(a, b).difference(sx(c, d)) =~= sx(a && !c, b && !d)); }
pub broadcast proof fn sx_sub(a: bool, b: bool, c: bool, d: bool)
    ensures #[trigger] sx(a, b).subset_of(sx(c, d)) == ((a ==> c) && (b ==> d)),
{
    if (a ==> c) && (b ==> d) { assert forall|x: int| sx(a, b).contains(x) implies sx(c, d).contains(x) by {} }
    if sx(a, b).subset_of(sx(c, d)) { if a { assert(sx(a, b).contains(0)); } if b { assert(sx(a, b).contains(1)); } }
}
pub broadcast proof fn sx_bounded(a: bool, b: bool) ensures #[trigger] bounded(sx(a, b), 2), {}
pub broadcast proof fn cx_closed_b(s: ISet<int>) ensures #[trigger] closed(cx_d(), s), {}
proof fn cx_drain(s: ISet<int>, pool: ISet<int>, s2: ISet<int>)
    requires s2 == s.union(pool), ensures drain_ok(cx_d(), s, pool, s2),
{
    assert(closed(cx_d(), s2));
    assert forall|c: int| pool.contains(c) && !s2.contains(c) implies !(cx_d()(c).subset_of(s2)) by { assert(s2.contains(c)); }
}
pub broadcast proof fn sx_empty()
    ensures #[trigger] sx(false, false) == ISet::<int>::empty(), { assert(sx(false, false) =~= ISet::<int>::empty()); }
pub broadcast proof fn cx_hts1(n: int, s: ISet<int>, h: Have, need: ISet<int>)
    requires n >= 0,
    ensures #[trigger] hashes_to_send(cx_d(), n, s, seq![h], need)
        == need.intersect(s).union(s.difference(h.last_sync).difference(h.bloom)),
{
    let hv = seq![h];
    assert(hv.len() == 1 && hv[0] == h);
    assert(all_last_sync(hv) =~= h.last_sync) by {
        assert forall|x: int| all_last_sync(hv).contains(x) == h.last_sync.contains(x) by {
            if h.last_sync.contains(x) { assert(hv[0].last_sync.contains(x)); }
        }
    }
    cx_reach(h.last_sync, n as nat);
    assert(closure(cx_d(), n, all_last_sync(hv)) =~= h.last_sync);
    let hs = s.difference(closure(cx_d(), n, all_last_sync(hv)));
    let miss = ISet::new(|h2: int| hs.contains(h2) && forall|i: int| 0 <= i < hv.len() ==> !(#[trigger] hv[i].bloom.contains(h2)));
    let sent = ISet::new(|h2: int| hs.contains(h2) && exists|m: int| miss.contains(m) && closure(cx_d(), n, ISet::<int>::empty().insert(h2)).contains(m));
    assert forall|x: int| hashes_to_send(cx_d(), n, s, hv, need).contains(x)
        == need.intersect(s).union(s.difference(h.last_sync).difference(h.bloom)).contains(x) by {
        cx_reach(ISet::<int>::empty().insert(x), n as nat);
        assert(closure(cx_d(), n, ISet::<int>::empty().insert(x)) =~= ISet::<int>::empty().insert(x));
        assert(sent.contains(x) == (hs.contains(x) && !h.bloom.contains(x))) by {
            if sent.contains(x) {
                let m = choose|m: int| miss.contains(m) && closure(cx_d(), n, ISet::<int>::empty().insert(x)).contains(m);
                assert(m == x);
                assert(miss.contains(x));
                assert(hv[0].bloom == h.bloom);
            }
            if hs.contains(x) && !h.bloom.contains(x) {
                assert(forall|i: int| 0 <= i < hv.len() ==> !(#[trigger] hv[i].bloom.contains(x))) by {
                    assert forall|i: int| 0 <= i < hv.len() implies !(#[trigger] hv[i].bloom.contains(x)) by { assert(i == 0); }
                }
                assert(miss.contains(x));
                assert(closure(cx_d(), n, ISet::<int>::empty().insert(x)).contains(x));
            }
        }
    }
}
pub open spec fn cw0() -> FW { FW { peers: seq![Peer { doc: sx(true, false), queue: sx(false, false), shared_heads: sx(false, false), last_sent_heads: sx(false, false), their_heads: None, their_have: Some(Seq::<Have>::empty()), their_need: None, sent_hashes: sx(false, false), in_flight: false, have_responded: false, needs_reset: false }, Peer { doc: sx(false, true), queue: sx(false, false), shared_heads: sx(false, false), last_sent_heads: sx(false, false), their_heads: None, their_have: Some(Seq::<Have>::empty()), their_need: None, sent_hashes: sx(false, false), in_flight: false, have_responded: false, needs_reset: false }], q: seq![Seq::<Msg>::empty(), Seq::<Msg>::empty()] } }
pub open spec fn cw1() -> FW { FW { peers: seq![Peer { doc: sx(true, false), queue: sx(false, false), shared_heads: sx(false, false), last_sent_heads: sx(true, false), their_heads: None, their_have: Some(Seq::<Have>::empty()), their_need: None, sent_hashes: sx(false, false), in_flight: true, have_responded: true, needs_reset: false }, Peer { doc: sx(false, true), queue: sx(false, false), shared_heads: sx(false, false), last_sent_heads: sx(false, false), their_heads: None, their_have: Some(Seq::<Have>::empty()), their_need: None, sent_hashes: sx(false, false), in_flight: false, have_responded: false, needs_reset: false }], q: seq![seq![Msg { heads: sx(true, false), need: sx(false, false), have: seq![Have { last_sync: sx(false, false), bloom: sx(true, false) }], changes: sx(false, false) }], Seq::<Msg>::empty()] } }
pub open spec fn cw2() -> FW { FW { peers: seq![Peer { doc: sx(true, false), queue: sx(false, false), shared_heads: sx(false, false), last_sent_heads: sx(true, false), their_heads: None, their_have: Some(Seq::<Have>::empty()), their_need: None, sent_hashes: sx(false, false), in_flight: true, have_responded: true, needs_reset: false }, Peer { doc: sx(false, true), queue: sx(false, false), shared_heads: sx(false, false), last_sent_heads: sx(false, true), their_heads: None, their_have: Some(Seq::<Have>::empty()), their_need: None, sent_hashes: sx(false, false), in_flight: true, have_responded: true, needs_reset: false }], q: seq![seq![Msg { heads: sx(true, false), need: sx(false, false), have: seq![Have { last_sync: sx(false, false), bloom: sx(true, false) }], changes: sx(false, false) }], seq![Msg { heads: sx(false, true), need: sx(false, false), have: seq![Have { last_sync: sx(false, false), bloom: sx(false, true) }], changes: sx(false, false) }]] } }
pub open spec fn cw3() -> FW { FW { peers: seq![Peer { doc: sx(true, false), queue: sx(false, false), shared_heads: sx(false, false), last_sent_heads: sx(true, false), their_heads: Some(sx(false, true)), their_have: Some(seq![Have { last_sync: sx(false, false), bloom: sx(false, true) }]), their_need: Some(sx(false, false)), sent_hashes: sx(false, false), in_flight: false, have_responded: true, needs_reset: false }, Peer { doc: sx(false, true), queue: sx(false, false), shared_heads: sx(false, false), last_sent_heads: sx(false, true), their_heads: None, their_have: Some(Seq::<Have>::empty()), their_need: None, sent_hashes: sx(false, false), in_flight: true, have_responded: true, needs_reset: false }], q: seq![seq![Msg { heads: sx(true, false), need: sx(false, false), have: seq![Have { last_sync: sx(false, false), bloom: sx(true, false) }], changes: sx(false, false) }], Seq::<Msg>::empty()] } }
pub open spec fn cw4() -> FW { FW { peers: seq![Peer { doc: sx(true, false), queue: sx(false, false), shared_heads: sx(false, false), last_sent_heads: sx(true, false), their_heads: Some(sx(false, true)), their_have: Some(seq![Have { last_sync: sx(false, false), bloom: sx(false, true) }]), their_need: Some(sx(false, false)), sent_hashes: sx(true, false), in_flight: true, have_responded: true, needs_reset: false }, Peer { doc: sx(false, true), queue: sx(false, false), shared_heads: sx(false, false), last_sent_heads: sx(false, true), their_heads: None, their_have: Some(Seq::<Have>::empty()), their_need: None, sent_hashes: sx(false, false), in_flight: true, have_responded: true, needs_reset: false }], q: seq![seq![Msg { heads: sx(true, false), need: sx(false, false), have: seq![Have { last_sync: sx(false, false), bloom: sx(true, false) }], changes: sx(false, false) }, Msg { heads: sx(true, false), need: sx(false, true), have: seq![Have { last_sync: sx(false, false), bloom: sx(true, false) }], changes: sx(true, false) }], Seq::<Msg>::empty()] } }
pub open spec fn cw5() -> FW { FW { peers: seq![Peer { doc: sx(true, false), queue: sx(false, false), shared_heads: sx(false, false), last_sent_heads: sx(true, false), their_heads: Some(sx(false, true)), their_have: Some(seq![Have { last_sync: sx(false, false), bloom: sx(false, true) }]), their_need: Some(sx(false, false)), sent_hashes: sx(true, false), in_flight: true, have_responded: true, needs_reset: false }, Peer { doc: sx(false, true), queue: sx(false, false), shared_heads: sx(false, false), last_sent_heads: sx(false, true), their_heads: Some(sx(true, false)), their_have: Some(seq![Have { last_sync: sx(false, false), bloom: sx(true, false) }]), their_need: Some(sx(false, false)), sent_hashes: sx(false, false), in_flight: false, have_responded: true, needs_reset: false }], q: seq![seq![Msg { heads: sx(true, false), need: sx(false, true), have: seq![Have { last_sync: sx(false, false), bloom: sx(true, false) }], changes: sx(true, false) }], Seq::<Msg>::empty()] } }
pub open spec fn cw6() -> FW { FW { peers: seq![Peer { doc: sx(true, false), queue: sx(false, false), shared_heads: sx(false, false), last_sent_heads: sx(true, false), their_heads: Some(sx(false, true)), their_have: Some(seq![Have { last_sync: sx(false, false), bloom: sx(false, true) }]), their_need: Some(sx(false, false)), sent_hashes: sx(true, false), in_flight: true, have_responded: true, needs_reset: false }, Peer { doc: sx(false, true), queue: sx(false, false), shared_heads: sx(false, false), last_sent_heads: sx(false, true), their_heads: Some(sx(true, false)), their_have: Some(seq![Have { last_sync: sx(false, false), bloom: sx(true, false) }]), their_need: Some(sx(false, false)), sent_hashes: sx(false, true), in_flight: true, have_responded: true, needs_reset: false }], q: seq![seq![Msg { heads: sx(true, false), need: sx(false, true), have: seq![Have { last_sync: sx(false, false), bloom: sx(true, false) }], changes: sx(true, false) }], seq![Msg { heads: sx(false, true), need: sx(true, false), have: seq![Have { last_sync: sx(false, false), bloom: sx(false, true) }], changes: sx(false, true) }]] } }
pub open spec fn cw7() -> FW { FW { peers: seq![Peer { doc: sx(true, true), queue: sx(false, false), shared_heads: sx(false, true), last_sent_heads: sx(true, false), their_heads: Some(sx(false, true)), their_have: Some(seq![Have { last_sync: sx(false, false), bloom: sx(false, true) }]), their_need: Some(sx(true, false)), sent_hashes: sx(true, false), in_flight: false, have_responded: true, needs_reset: false }, Peer { doc: sx(false, true), queue: sx(false, false), shared_heads: sx(false, false), last_sent_heads: sx(false, true), their_heads: Some(sx(true, false)), their_have: Some(seq![Have { last_sync: sx(false, false), bloom: sx(true, false) }]), their_need: Some(sx(false, false)), sent_hashes: sx(false, true), in_flight: true, have_responded: true, needs_reset: false }], q: seq![seq![Msg { heads: sx(true, false), need: sx(false, true), have: seq![Have { last_sync: sx(false, false), bloom: sx(true, false) }], changes: sx(true, false) }], Seq::<Msg>::empty()] } }
pub open spec fn cw8() -> FW { FW { peers: seq![Peer { doc: sx(true, true), queue: sx(false, false), shared_heads: sx(false, true), last_sent_heads: sx(true, true), their_heads: Some(sx(false, true)), their_have: Some(seq![Have { last_sync: sx(false, false), bloom: sx(false, true) }]), their_need: Some(sx(true, false)), sent_hashes: sx(true, false), in_flight: true, have_responded: true, needs_reset: false }, Peer { doc: sx(false, true), queue: sx(false, false), shared_heads: sx(false, false), last_sent_heads: sx(false, true), their_heads: Some(sx(true, false)), their_have: Some(seq![Have { last_sync: sx(false, false), bloom: sx(true, false) }]), their_need: Some(sx(false, false)), sent_hashes: sx(false, true), in_flight: true, have_responded: true, needs_reset: false }], q: seq![seq![Msg { heads: sx(true, false), need: sx(false, true), have: seq![Have { last_sync: sx(false, false), bloom: sx(true, false) }], changes: sx(true, false) }, Msg { heads: sx(true, true), need: sx(false, false), have: seq![Have { last_sync: sx(false, true), bloom: sx(true, false) }], changes: sx(false, false) }], Seq::<Msg>::empty()] } }
pub open spec fn cw9() -> FW { FW { peers: seq![Peer { doc: sx(true, true), queue: sx(false, false), shared_heads: sx(false, true), last_sent_heads: sx(true, true), their_heads: Some(sx(false, true)), their_have: Some(seq![Have { last_sync: sx(false, false), bloom: sx(false, true) }]), their_need: Some(sx(true, false)), sent_hashes: sx(true, false), in_flight: true, have_responded: true, needs_reset: false }, Peer { doc: sx(false, true), queue: sx(false, false), shared_heads: sx(false, false), last_sent_heads: sx(false, true), their_heads: Some(sx(true, false)), their_have: Some(seq![Have { last_sync: sx(false, false), bloom: sx(true, false) }]), their_need: Some(sx(false, false)), sent_hashes: sx(false, true), in_flight: true, have_responded: true, needs_reset: false }], q: seq![seq![Msg { heads: sx(true, true), need: sx(false, false), have: seq![Have { last_sync: sx(false, true), bloom: sx(true, false) }], changes: sx(false, false) }], Seq::<Msg>::empty()] } }
pub open spec fn cw10() -> FW { FW { peers: seq![Peer { doc: sx(true, true), queue: sx(false, false), shared_heads: sx(false, true), last_sent_heads: sx(true, true), their_heads: Some(sx(false, true)), their_have: Some(seq![Have { last_sync: sx(false, false), bloom: sx(false, true) }]), their_need: Some(sx(true, false)), sent_hashes: sx(true, false), in_flight: true, have_responded: true, needs_reset: false }, Peer { doc: sx(false, true), queue: sx(false, false), shared_heads: sx(false, true), last_sent_heads: sx(false, true), their_heads: Some(sx(true, true)), their_have: Some(seq![Have { last_sync: sx(false, true), bloom: sx(true, false) }]), their_need: Some(sx(false, false)), sent_hashes: sx(false, false), in_flight: false, have_responded: true, needs_reset: false }], q: seq![Seq::<Msg>::empty(), Seq::<Msg>::empty()] } }
pub open spec fn cw11() -> FW { FW { peers: seq![Peer { doc: sx(true, true), queue: sx(false, false), shared_heads: sx(false, true), last_sent_heads: sx(true, true), their_heads: Some(sx(false, true)), their_have: Some(seq![Have { last_sync: sx(false, false), bloom: sx(false, true) }]), their_need: Some(sx(true, false)), sent_hashes: sx(true, false), in_flight: true, have_responded: true, needs_reset: false }, Peer { doc: sx(false, true), queue: sx(false, false), shared_heads: sx(false, true), last_sent_heads: sx(false, true), their_heads: Some(sx(true, true)), their_have: Some(seq![Have { last_sync: sx(false, true), bloom: sx(true, false) }]), their_need: Some(sx(false, false)), sent_hashes: sx(false, false), in_flight: true, have_responded: true, needs_reset: false }], q: seq![Seq::<Msg>::empty(), seq![Msg { heads: sx(false, true), need: sx(true, false), have: seq![Have { last_sync: sx(false, true), bloom: sx(false, false) }], changes: sx(false, false) }]] } }
pub open spec fn cw12() -> FW { FW { peers: seq![Peer { doc: sx(true, true), queue: sx(false, false), shared_heads: sx(false, true), last_sent_heads: sx(true, true), their_heads: Some(sx(false, true)), their_have: Some(seq![Have { last_sync: sx(false, true), bloom: sx(false, false) }]), their_need: Some(sx(true, false)), sent_hashes: sx(true, false), in_flight: false, have_responded: true, needs_reset: false }, Peer { doc: sx(false, true), queue: sx(false, false), shared_heads: sx(false, true), last_sent_heads: sx(false, true), their_heads: Some(sx(true, true)), their_have: Some(seq![Have { last_sync: sx(false, true), bloom: sx(true, false) }]), their_need: Some(sx(false, false)), sent_hashes: sx(false, false), in_flight: true, have_responded: true, needs_reset: false }], q: seq![Seq::<Msg>::empty(), Seq::<Msg>::empty()] } }
pub open spec fn cw13() -> FW { FW { peers: seq![Peer { doc: sx(true, true), queue: sx(false, false), shared_heads: sx(false, true), last_sent_heads: sx(true, true), their_heads: Some(sx(false, true)), their_have: Some(seq![Have { last_sync: sx(false, true), bloom: sx(false, false) }]), their_need: Some(sx(true, false)), sent_hashes: sx(true, false), in_flight: true, have_responded: true, needs_reset: false }, Peer { doc: sx(false, true), queue: sx(false, false), shared_heads: sx(false, true), last_sent_heads: sx(false, true), their_heads: Some(sx(true, true)), their_have: Some(seq![Have { last_sync: sx(false, true), bloom: sx(true, false) }]), their_need: Some(sx(false, false)), sent_hashes: sx(false, false), in_flight: true, have_responded: true, needs_reset: false }], q: seq![seq![Msg { heads: sx(true, true), need: sx(false, false), have: seq![Have { last_sync: sx(false, true), bloom: sx(true, false) }], changes: sx(false, false) }], Seq::<Msg>::empty()] } }
pub open spec fn cw14() -> FW { FW { peers: seq![Peer { doc: sx(true, true), queue: sx(false, false), shared_heads: sx(false, true), last_sent_heads: sx(true, true), their_heads: Some(sx(false, true)), their_have: Some(seq![Have { last_sync: sx(false, true), bloom: sx(false, false) }]), their_need: Some(sx(true, false)), sent_hashes: sx(true, false), in_flight: true, have_responded: true, needs_reset: false }, Peer { doc: sx(false, true), queue: sx(false, false), shared_heads: sx(false, true), last_sent_heads: sx(false, true), their_heads: Some(sx(true, true)), their_have: Some(seq![Have { last_sync: sx(false, true), bloom: sx(true, false) }]), their_need: Some(sx(false, false)), sent_hashes: sx(false, false), in_flight: false, have_responded: true, needs_reset: false }], q: seq![Seq::<Msg>::empty(), Seq::<Msg>::empty()] } }
pub open spec fn cw15() -> FW { FW { peers: seq![Peer { doc: sx(true, true), queue: sx(false, false), shared_heads: sx(false, true), last_sent_heads: sx(true, true), their_heads: Some(sx(false, true)), their_have: Some(seq![Have { last_sync: sx(false, true), bloom: sx(false, false) }]), their_need: Some(sx(true, false)), sent_hashes: sx(true, false), in_flight: true, have_responded: true, needs_reset: false }, Peer { doc: sx(false, true), queue: sx(false, false), shared_heads: sx(false, true), last_sent_heads: sx(false, true), their_heads: Some(sx(true, true)), their_have: Some(seq![Have { last_sync: sx(false, true), bloom: sx(true, false) }]), their_need: Some(sx(false, false)), sent_hashes: sx(false, false), in_flight: true, have_responded: true, needs_reset: false }], q: seq![Seq::<Msg>::empty(), seq![Msg { heads: sx(false, true), need: sx(true, false), have: seq![Have { last_sync: sx(false, true), bloom: sx(false, false) }], changes: sx(false, false) }]] } }
pub open spec fn cw16() -> FW { FW { peers: seq![Peer { doc: sx(true, true), queue: sx(false, false), shared_heads: sx(false, true), last_sent_heads: sx(true, true), their_heads: Some(sx(false, true)), their_have: Some(seq![Have { last_sync: sx(false, true), bloom: sx(false, false) }]), their_need: Some(sx(true, false)), sent_hashes: sx(true, false), in_flight: false, have_responded: true, needs_reset: false }, Peer { doc: sx(false, true), queue: sx(false, false), shared_heads: sx(false, true), last_sent_heads: sx(false, true), their_heads: Some(sx(true, true)), their_have: Some(seq![Have { last_sync: sx(false, true), bloom: sx(true, false) }]), their_need: Some(sx(false, false)), sent_hashes: sx(false, false), in_flight: true, have_responded: true, needs_reset: false }], q: seq![Seq::<Msg>::empty(), Seq::<Msg>::empty()] } }
pub open spec fn cw17() -> FW { FW { peers: seq![Peer { doc: sx(true, true), queue: sx(false, false), shared_heads: sx(false, true), last_sent_heads: sx(true, true), their_heads: Some(sx(false, true)), their_have: Some(seq![Have { last_sync: sx(false, true), bloom: sx(false, false) }]), their_need: Some(sx(true, false)), sent_hashes: sx(true, false), in_flight: true, have_responded: true, needs_reset: false }, Peer { doc: sx(false, true), queue: sx(false, false), shared_heads: sx(false, true), last_sent_heads: sx(false, true), their_heads: Some(sx(true, true)), their_have: Some(seq![Have { last_sync: sx(false, true), bloom: sx(true, false) }]), their_need: Some(sx(false, false)), sent_hashes: sx(false, false), in_flight: true, have_responded: true, needs_reset: false }], q: seq![seq![Msg { heads: sx(true, true), need: sx(false, false), have: seq![Have { last_sync: sx(false, true), bloom: sx(true, false) }], changes: sx(false, false) }], Seq::<Msg>::empty()] } }
pub open spec fn cst(i: int) -> SStep {
    if i == 0 { SStep::Gen { who: 0, bloom: sx(true, false), fake: false } } else
    if i == 1 { SStep::Gen { who: 1, bloom: sx(false, true), fake: false } } else
    if i == 2 { SStep::Recv { who: 0, s2: sx(true, false) } } else
    if i == 3 { SStep::Gen { who: 0, bloom: sx(true, false), fake: false } } else
    if i == 4 { SStep::Recv { who: 1, s2: sx(false, true) } } else
    if i == 5 { SStep::Gen { who: 1, bloom: sx(false, true), fake: false } } else
    if i == 6 { SStep::Recv { who: 0, s2: sx(true, true) } } else
    if i == 7 { SStep::Gen { who: 0, bloom: sx(true, false), fake: false } } else
    if i == 8 { SStep::DropRecv { who: 1, touch: false, clear: false } } else
    if i == 9 { SStep::Recv { who: 1, s2: sx(false, true) } } else
    if i == 10 { SStep::Gen { who: 1, bloom: sx(false, false), fake: false } } else
    if i == 11 { SStep::Recv { who: 0, s2: sx(true, true) } } else
    if i == 12 { SStep::Gen { who: 0, bloom: sx(true, false), fake: false } } else
    if i == 13 { SStep::Recv { who: 1, s2: sx(false, true) } } else
    if i == 14 { SStep::Gen { who: 1, bloom: sx(false, false), fake: false } } else
    if i == 15 { SStep::Recv { who: 0, s2: sx(true, true) } } else
    if i == 16 { SStep::Gen { who: 0, bloom: sx(true, false), fake: false } } else { SStep::Reconnect }
}
// 17 steps
// ---- per-step lemmas ----
proof fn lemma_cx0() ensures snext(cx_d(), 2, cw0(), cst(0), cw1()),
{
    broadcast use bc_closure, bc_heads, bc_missing, sx_contains, sx_eq, sx_union, sx_inter, sx_diff, sx_sub, sx_bounded, cx_closed_b, sx_empty, cx_hts1;
    let f = cw0(); let f2 = cw1();
    let p = f.peers[0];
    assert(must_reset(p) == false);
    reveal(whole);
    assert(send_set(cx_d(), 2, p) == sx(false, false));
    let r = gen(cx_d(), 2, p, sx(true, false), false);
    assert(r.0 == f2.peers[0]);
    assert(r.1 == Some(Msg { heads: sx(true, false), need: sx(false, false), have: seq![Have { last_sync: sx(false, false), bloom: sx(true, false) }], changes: sx(false, false) }));
    assert(f2.peers =~= f.peers.update(0, r.0));
    assert(f2.q[0] =~= f.q[0].push(r.1.unwrap()));
    assert(f2.q[1] =~= f.q[1]);
    assert(f2.q =~= f.q.update(0, f.q[0].push(r.1.unwrap())));
    assert(sguard(cx_d(), 2, f, cst(0)));
    assert(f2 == sapply(cx_d(), 2, f, cst(0)));
}
proof fn lemma_cx1() ensures snext(cx_d(), 2, cw1(), cst(1), cw2()),
{
    broadcast use bc_closure, bc_heads, bc_missing, sx_contains, sx_eq, sx_union, sx_inter, sx_diff, sx_sub, sx_bounded, cx_closed_b, sx_empty, cx_hts1;
    let f = cw1(); let f2 = cw2();
    let p = f.peers[1];
    assert(must_reset(p) == false);
    reveal(whole);
    assert(send_set(cx_d(), 2, p) == sx(false, false));
    let r = gen(cx_d(), 2, p, sx(false, true), false);
    assert(r.0 == f2.peers[1]);
    assert(r.1 == Some(Msg { heads: sx(false, true), need: sx(false, false), have: seq![Have { last_sync: sx(false, false), bloom: sx(false, true) }], changes: sx(false, false) }));
    assert(f2.peers =~= f.peers.update(1, r.0));
    assert(f2.q[1] =~= f.q[1].push(r.1.unwrap()));
    assert(f2.q[0] =~= f.q[0]);
    assert(f2.q =~= f.q.update(1, f.q[1].push(r.1.unwrap())));
    assert(sguard(cx_d(), 2, f, cst(1)));
    assert(f2 == sapply(cx_d(), 2, f, cst(1)));
}
proof fn lemma_cx2() ensures snext(cx_d(), 2, cw2(), cst(2), cw3()),
{
    broadcast use bc_closure, bc_heads, bc_missing, sx_contains, sx_eq, sx_union, sx_inter, sx_diff, sx_sub, sx_bounded, cx_closed_b, sx_empty, cx_hts1;
    let f = cw2(); let f2 = cw3();
    let m = f.q[1][0];
    let p1 = recv(cx_d(), 2, f.peers[0], m, sx(true, false));
    let p0 = f.peers[0];
    assert(p1.doc == f2.peers[0].doc);
    assert(p1.queue == f2.peers[0].queue);
    assert(p1.shared_heads == f2.peers[0].shared_heads);
    assert(p1.last_sent_heads == f2.peers[0].last_sent_heads);
    assert(p1.their_heads == f2.peers[0].their_heads);
    assert(p1.their_have == f2.peers[0].their_have);
    assert(p1.their_need == f2.peers[0].their_need);
    assert(p1.sent_hashes == f2.peers[0].sent_hashes);
    assert(p1.in_flight == f2.peers[0].in_flight);
    assert(p1.have_responded == f2.peers[0].have_responded);
    assert(p1.needs_reset == f2.peers[0].needs_reset);
    assert(p1 == f2.peers[0]);
    assert(f2.peers =~= f.peers.update(0, p1));
    assert(f2.q[1] =~= f.q[1].subrange(1, f.q[1].len() as int));
    assert(f2.q[0] =~= f.q[0]);
    assert(f2.q =~= f.q.update(1, f.q[1].subrange(1, f.q[1].len() as int)));
    cx_drain(f.peers[0].doc, f.peers[0].queue.union(m.changes), sx(true, false));
    assert(sguard(cx_d(), 2, f, cst(2)));
    assert(f2 == sapply(cx_d(), 2, f, cst(2)));
}
proof fn lemma_cx3() ensures snext(cx_d(), 2, cw3(), cst(3), cw4()),
{
    broadcast use bc_closure, bc_heads, bc_missing, sx_contains, sx_eq, sx_union, sx_inter, sx_diff, sx_sub, sx_bounded, cx_closed_b, sx_empty, cx_hts1;
    let f = cw3(); let f2 = cw4();
    let p = f.peers[0];
    assert(must_reset(p) == false);
    reveal(whole);
    assert(send_set(cx_d(), 2, p) == sx(true, false));
    let r = gen(cx_d(), 2, p, sx(true, false), false);
    assert(r.0 == f2.peers[0]);
    assert(r.1 == Some(Msg { heads: sx(true, false), need: sx(false, true), have: seq![Have { last_sync: sx(false, false), bloom: sx(true, false) }], changes: sx(true, false) }));
    assert(f2.peers =~= f.peers.update(0, r.0));
    assert(f2.q[0] =~= f.q[0].push(r.1.unwrap()));
    assert(f2.q[1] =~= f.q[1]);
    assert(f2.q =~= f.q.update(0, f.q[0].push(r.1.unwrap())));
    assert(sguard(cx_d(), 2, f, cst(3)));
    assert(f2 == sapply(cx_d(), 2, f, cst(3)));
}
proof fn lemma_cx4() ensures snext(cx_d(), 2, cw4(), cst(4), cw5()),
{
    broadcast use bc_closure, bc_heads, bc_missing, sx_contains, sx_eq, sx_union, sx_inter, sx_diff, sx_sub, sx_bounded, cx_closed_b, sx_empty, cx_hts1;
    let f = cw4(); let f2 = cw5();
    let m = f.q[0][0];
    let p1 = recv(cx_d(), 2, f.peers[1], m, sx(false, true));
    let p0 = f.peers[1];
    assert(p1.doc == f2.peers[1].doc);
    assert(p1.queue == f2.peers[1].queue);
    assert(p1.shared_heads == f2.peers[1].shared_heads);
    assert(p1.last_sent_heads == f2.peers[1].last_sent_heads);
    assert(p1.their_heads == f2.peers[1].their_heads);
    assert(p1.their_have == f2.peers[1].their_have);
    assert(p1.their_need == f2.peers[1].their_need);
    assert(p1.sent_hashes == f2.peers[1].sent_hashes);
    assert(p1.in_flight == f2.peers[1].in_flight);
    assert(p1.have_responded == f2.peers[1].have_responded);
    assert(p1.needs_reset == f2.peers[1].needs_reset);
    assert(p1 == f2.peers[1]);
    assert(f2.peers =~= f.peers.update(1, p1));
    assert(f2.q[0] =~= f.q[0].subrange(1, f.q[0].len() as int));
    assert(f2.q[1] =~= f.q[1]);
    assert(f2.q =~= f.q.update(0, f.q[0].subrange(1, f.q[0].len() as int)));
    cx_drain(f.peers[1].doc, f.peers[1].queue.union(m.changes), sx(false, true));
    assert(sguard(cx_d(), 2, f, cst(4)));
    assert(f2 == sapply(cx_d(), 2, f, cst(4)));
}
proof fn lemma_cx5() ensures snext(cx_d(), 2, cw5(), cst(5), cw6()),
{
    broadcast use bc_closure, bc_heads, bc_missing, sx_contains, sx_eq, sx_union, sx_inter, sx_diff, sx_sub, sx_bounded, cx_closed_b, sx_empty, cx_hts1;
    let f = cw5(); let f2 = cw6();
    let p = f.peers[1];
    assert(must_reset(p) == false);
    reveal(whole);
    assert(send_set(cx_d(), 2, p) == sx(false, true));
    let r = gen(cx_d(), 2, p, sx(false, true), false);
    assert(r.0 == f2.peers[1]);
    assert(r.1 == Some(Msg { heads: sx(false, true), need: sx(true, false), have: seq![Have { last_sync: sx(false, false), bloom: sx(false, true) }], changes: sx(false, true) }));
    assert(f2.peers =~= f.peers.update(1, r.0));
    assert(f2.q[1] =~= f.q[1].push(r.1.unwrap()));
    assert(f2.q[0] =~= f.q[0]);
    assert(f2.q =~= f.q.update(1, f.q[1].push(r.1.unwrap())));
    assert(sguard(cx_d(), 2, f, cst(5)));
    assert(f2 == sapply(cx_d(), 2, f, cst(5)));
}
proof fn lemma_cx6() ensures snext(cx_d(), 2, cw6(), cst(6), cw7()),
{
    broadcast use bc_closure, bc_heads, bc_missing, sx_contains, sx_eq, sx_union, sx_inter, sx_diff, sx_sub, sx_bounded, cx_closed_b, sx_empty, cx_hts1;
    let f = cw6(); let f2 = cw7();
    let m = f.q[1][0];
    let p1 = recv(cx_d(), 2, f.peers[0], m, sx(true, true));
    let p0 = f.peers[0];
    assert(p1.doc == f2.peers[0].doc);
    assert(p1.queue == f2.peers[0].queue);
    assert(p1.shared_heads == f2.peers[0].shared_heads);
    assert(p1.last_sent_heads == f2.peers[0].last_sent_heads);
    assert(p1.their_heads == f2.peers[0].their_heads);
    assert(p1.their_have == f2.peers[0].their_have);
    assert(p1.their_need == f2.peers[0].their_need);
    assert(p1.sent_hashes == f2.peers[0].sent_hashes);
    assert(p1.in_flight == f2.peers[0].in_flight);
    assert(p1.have_responded == f2.peers[0].have_responded);
    assert(p1.needs_reset == f2.peers[0].needs_reset);
    assert(p1 == f2.peers[0]);
    assert(f2.peers =~= f.peers.update(0, p1));
    assert(f2.q[1] =~= f.q[1].subrange(1, f.q[1].len() as int));
    assert(f2.q[0] =~= f.q[0]);
    assert(f2.q =~= f.q.update(1, f.q[1].subrange(1, f.q[1].len() as int)));
    cx_drain(f.peers[0].doc, f.peers[0].queue.union(m.changes), sx(true, true));
    assert(sguard(cx_d(), 2, f, cst(6)));
    assert(f2 == sapply(cx_d(), 2, f, cst(6)));
}
proof fn lemma_cx7() ensures snext(cx_d(), 2, cw7(), cst(7), cw8()),
{
    broadcast use bc_closure, bc_heads, bc_missing, sx_contains, sx_eq, sx_union, sx_inter, sx_diff, sx_sub, sx_bounded, cx_closed_b, sx_empty, cx_hts1;
    let f = cw7(); let f2 = cw8();
    let p = f.peers[0];
    assert(must_reset(p) == false);
    reveal(whole);
    assert(send_set(cx_d(), 2, p) == sx(false, false));
    let r = gen(cx_d(), 2, p, sx(true, false), false);
    assert(r.0 == f2.peers[0]);
    assert(r.1 == Some(Msg { heads: sx(true, true), need: sx(false, false), have: seq![Have { last_sync: sx(false, true), bloom: sx(true, false) }], changes: sx(false, false) }));
    assert(f2.peers =~= f.peers.update(0, r.0));
    assert(f2.q[0] =~= f.q[0].push(r.1.unwrap()));
    assert(f2.q[1] =~= f.q[1]);
    assert(f2.q =~= f.q.update(0, f.q[0].push(r.1.unwrap())));
    assert(sguard(cx_d(), 2, f, cst(7)));
    assert(f2 == sapply(cx_d(), 2, f, cst(7)));
}
proof fn lemma_cx8() ensures snext(cx_d(), 2, cw8(), cst(8), cw9()),
{
    broadcast use bc_closure, bc_heads, bc_missing, sx_contains, sx_eq, sx_union, sx_inter, sx_diff, sx_sub, sx_bounded, cx_closed_b, sx_empty, cx_hts1;
    let f = cw8(); let f2 = cw9();
    assert(f2.peers =~= f.peers);
    assert(f2.q[0] =~= f.q[0].subrange(1, f.q[0].len() as int));
    assert(f2.q[1] =~= f.q[1]);
    assert(f2.q =~= f.q.update(0, f.q[0].subrange(1, f.q[0].len() as int)));
    assert(sguard(cx_d(), 2, f, cst(8)));
    assert(f2 == sapply(cx_d(), 2, f, cst(8)));
}
proof fn lemma_cx9() ensures snext(cx_d(), 2, cw9(), cst(9), cw10()),
{
    broadcast use bc_closure, bc_heads, bc_missing, sx_contains, sx_eq, sx_union, sx_inter, sx_diff, sx_sub, sx_bounded, cx_closed_b, sx_empty, cx_hts1;
    let f = cw9(); let f2 = cw10();
    let m = f.q[0][0];
    let p1 = recv(cx_d(), 2, f.peers[1], m, sx(false, true));
    let p0 = f.peers[1];
    assert(p1.doc == f2.peers[1].doc);
    assert(p1.queue == f2.peers[1].queue);
    assert(p1.shared_heads == f2.peers[1].shared_heads);
    assert(p1.last_sent_heads == f2.peers[1].last_sent_heads);
    assert(p1.their_heads == f2.peers[1].their_heads);
    assert(p1.their_have == f2.peers[1].their_have);
    assert(p1.their_need == f2.peers[1].their_need);
    assert(p1.sent_hashes == f2.peers[1].sent_hashes);
    assert(p1.in_flight == f2.peers[1].in_flight);
    assert(p1.have_responded == f2.peers[1].have_responded);
    assert(p1.needs_reset == f2.peers[1].needs_reset);
    assert(p1 == f2.peers[1]);
    assert(f2.peers =~= f.peers.update(1, p1));
    assert(f2.q[0] =~= f.q[0].subrange(1, f.q[0].len() as int));
    assert(f2.q[1] =~= f.q[1]);
    assert(f2.q =~= f.q.update(0, f.q[0].subrange(1, f.q[0].len() as int)));
    cx_drain(f.peers[1].doc, f.peers[1].queue.union(m.changes), sx(false, true));
    assert(sguard(cx_d(), 2, f, cst(9)));
    assert(f2 == sapply(cx_d(), 2, f, cst(9)));
}
proof fn lemma_cx10() ensures snext(cx_d(), 2, cw10(), cst(10), cw11()),
{
    broadcast use bc_closure, bc_heads, bc_missing, sx_contains, sx_eq, sx_union, sx_inter, sx_diff, sx_sub, sx_bounded, cx_closed_b, sx_empty, cx_hts1;
    let f = cw10(); let f2 = cw11();
    let p = f.peers[1];
    assert(must_reset(p) == false);
    reveal(whole);
    assert(send_set(cx_d(), 2, p) == sx(false, false));
    let r = gen(cx_d(), 2, p, sx(false, false), false);
    assert(r.0 == f2.peers[1]);
    assert(r.1 == Some(Msg { heads: sx(false, true), need: sx(true, false), have: seq![Have { last_sync: sx(false, true), bloom: sx(false, false) }], changes: sx(false, false) }));
    assert(f2.peers =~= f.peers.update(1, r.0));
    assert(f2.q[1] =~= f.q[1].push(r.1.unwrap()));
    assert(f2.q[0] =~= f.q[0]);
    assert(f2.q =~= f.q.update(1, f.q[1].push(r.1.unwrap())));
    assert(sguard(cx_d(), 2, f, cst(10)));
    assert(f2 == sapply(cx_d(), 2, f, cst(10)));
}
proof fn lemma_cx11() ensures snext(cx_d(), 2, cw11(), cst(11), cw12()),
{
    broadcast use bc_closure, bc_heads, bc_missing, sx_contains, sx_eq, sx_union, sx_inter, sx_diff, sx_sub, sx_bounded, cx_closed_b, sx_empty, cx_hts1;
    let f = cw11(); let f2 = cw12();
    let m = f.q[1][0];
    let p1 = recv(cx_d(), 2, f.peers[0], m, sx(true, true));
    let p0 = f.peers[0];
    assert(p1.doc == f2.peers[0].doc);
    assert(p1.queue == f2.peers[0].queue);
    assert(p1.shared_heads == f2.peers[0].shared_heads);
    assert(p1.last_sent_heads == f2.peers[0].last_sent_heads);
    assert(p1.their_heads == f2.peers[0].their_heads);
    assert(p1.their_have == f2.peers[0].their_have);
    assert(p1.their_need == f2.peers[0].their_need);
    assert(p1.sent_hashes == f2.peers[0].sent_hashes);
    assert(p1.in_flight == f2.peers[0].in_flight);
    assert(p1.have_responded == f2.peers[0].have_responded);
    assert(p1.needs_reset == f2.peers[0].needs_reset);
    assert(p1 == f2.peers[0]);
    assert(f2.peers =~= f.peers.update(0, p1));
    assert(f2.q[1] =~= f.q[1].subrange(1, f.q[1].len() as int));
    assert(f2.q[0] =~= f.q[0]);
    assert(f2.q =~= f.q.update(1, f.q[1].subrange(1, f.q[1].len() as int)));
    cx_drain(f.peers[0].doc, f.peers[0].queue.union(m.changes), sx(true, true));
    assert(sguard(cx_d(), 2, f, cst(11)));
    assert(f2 == sapply(cx_d(), 2, f, cst(11)));
}
proof fn lemma_cx12() ensures snext(cx_d(), 2, cw12(), cst(12), cw13()),
{
    broadcast use bc_closure, bc_heads, bc_missing, sx_contains, sx_eq, sx_union, sx_inter, sx_diff, sx_sub, sx_bounded, cx_closed_b, sx_empty, cx_hts1;
    let f = cw12(); let f2 = cw13();
    let p = f.peers[0];
    assert(must_reset(p) == false);
    reveal(whole);
    assert(send_set(cx_d(), 2, p) == sx(false, false));
    let r = gen(cx_d(), 2, p, sx(true, false), false);
    assert(r.0 == f2.peers[0]);
    assert(r.1 == Some(Msg { heads: sx(true, true), need: sx(false, false), have: seq![Have { last_sync: sx(false, true), bloom: sx(true, false) }], changes: sx(false, false) }));
    assert(f2.peers =~= f.peers.update(0, r.0));
    assert(f2.q[0] =~= f.q[0].push(r.1.unwrap()));
    assert(f2.q[1] =~= f.q[1]);
    assert(f2.q =~= f.q.update(0, f.q[0].push(r.1.unwrap())));
    assert(sguard(cx_d(), 2, f, cst(12)));
    assert(f2 == sapply(cx_d(), 2, f, cst(12)));
}
proof fn lemma_cx13() ensures snext(cx_d(), 2, cw13(), cst(13), cw14()),
{
    broadcast use bc_closure, bc_heads, bc_missing, sx_contains, sx_eq, sx_union, sx_inter, sx_diff, sx_sub, sx_bounded, cx_closed_b, sx_empty, cx_hts1;
    let f = cw13(); let f2 = cw14();
    let m = f.q[0][0];
    let p1 = recv(cx_d(), 2, f.peers[1], m, sx(false, true));
    let p0 = f.peers[1];
    assert(p1.doc == f2.peers[1].doc);
    assert(p1.queue == f2.peers[1].queue);
    assert(p1.shared_heads == f2.peers[1].shared_heads);
    assert(p1.last_sent_heads == f2.peers[1].last_sent_heads);
    assert(p1.their_heads == f2.peers[1].their_heads);
    assert(p1.their_have == f2.peers[1].their_have);
    assert(p1.their_need == f2.peers[1].their_need);
    assert(p1.sent_hashes == f2.peers[1].sent_hashes);
    assert(p1.in_flight == f2.peers[1].in_flight);
    assert(p1.have_responded == f2.peers[1].have_responded);
    assert(p1.needs_reset == f2.peers[1].needs_reset);
    assert(p1 == f2.peers[1]);
    assert(f2.peers =~= f.peers.update(1, p1));
    assert(f2.q[0] =~= f.q[0].subrange(1, f.q[0].len() as int));
    assert(f2.q[1] =~= f.q[1]);
    assert(f2.q =~= f.q.update(0, f.q[0].subrange(1, f.q[0].len() as int)));
    cx_drain(f.peers[1].doc, f.peers[1].queue.union(m.changes), sx(false, true));
    assert(sguard(cx_d(), 2, f, cst(13)));
    assert(f2 == sapply(cx_d(), 2, f, cst(13)));
}
proof fn lemma_cx14() ensures snext(cx_d(), 2, cw14(), cst(14), cw15()),
{
    broadcast use bc_closure, bc_heads, bc_missing, sx_contains, sx_eq, sx_union, sx_inter, sx_diff, sx_sub, sx_bounded, cx_closed_b, sx_empty, cx_hts1;
    let f = cw14(); let f2 = cw15();
    let p = f.peers[1];
    assert(must_reset(p) == false);
    reveal(whole);
    assert(send_set(cx_d(), 2, p) == sx(false, false));
    let r = gen(cx_d(), 2, p, sx(false, false), false);
    assert(r.0 == f2.peers[1]);
    assert(r.1 == Some(Msg { heads: sx(false, true), need: sx(true, false), have: seq![Have { last_sync: sx(false, true), bloom: sx(false, false) }], changes: sx(false, false) }));
    assert(f2.peers =~= f.peers.update(1, r.0));
    assert(f2.q[1] =~= f.q[1].push(r.1.unwrap()));
    assert(f2.q[0] =~= f.q[0]);
    assert(f2.q =~= f.q.update(1, f.q[1].push(r.1.unwrap())));
    assert(sguard(cx_d(), 2, f, cst(14)));
    assert(f2 == sapply(cx_d(), 2, f, cst(14)));
}
proof fn lemma_cx15() ensures snext(cx_d(), 2, cw15(), cst(15), cw16()),
{
    broadcast use bc_closure, bc_heads, bc_missing, sx_contains, sx_eq, sx_union, sx_inter, sx_diff, sx_sub, sx_bounded, cx_closed_b, sx_empty, cx_hts1;
    let f = cw15(); let f2 = cw16();
    let m = f.q[1][0];
    let p1 = recv(cx_d(), 2, f.peers[0], m, sx(true, true));
    let p0 = f.peers[0];
    assert(p1.doc == f2.peers[0].doc);
    assert(p1.queue == f2.peers[0].queue);
    assert(p1.shared_heads == f2.peers[0].shared_heads);
    assert(p1.last_sent_heads == f2.peers[0].last_sent_heads);
    assert(p1.their_heads == f2.peers[0].their_heads);
    assert(p1.their_have == f2.peers[0].their_have);
    assert(p1.their_need == f2.peers[0].their_need);
    assert(p1.sent_hashes == f2.peers[0].sent_hashes);
    assert(p1.in_flight == f2.peers[0].in_flight);
    assert(p1.have_responded == f2.peers[0].have_responded);
    assert(p1.needs_reset == f2.peers[0].needs_reset);
    assert(p1 == f2.peers[0]);
    assert(f2.peers =~= f.peers.update(0, p1));
    assert(f2.q[1] =~= f.q[1].subrange(1, f.q[1].len() as int));
    assert(f2.q[0] =~= f.q[0]);
    assert(f2.q =~= f.q.update(1, f.q[1].subrange(1, f.q[1].len() as int)));
    cx_drain(f.peers[0].doc, f.peers[0].queue.union(m.changes), sx(true, true));
    assert(sguard(cx_d(), 2, f, cst(15)));
    assert(f2 == sapply(cx_d(), 2, f, cst(15)));
}
proof fn lemma_cx16() ensures snext(cx_d(), 2, cw16(), cst(16), cw17()),
{
    broadcast use bc_closure, bc_heads, bc_missing, sx_contains, sx_eq, sx_union, sx_inter, sx_diff, sx_sub, sx_bounded, cx_closed_b, sx_empty, cx_hts1;
    let f = cw16(); let f2 = cw17();
    let p = f.peers[0];
    assert(must_reset(p) == false);
    reveal(whole);
    assert(send_set(cx_d(), 2, p) == sx(false, false));
    let r = gen(cx_d(), 2, p, sx(true, false), false);
    assert(r.0 == f2.peers[0]);
    assert(r.1 == Some(Msg { heads: sx(true, true), need: sx(false, false), have: seq![Have { last_sync: sx(false, true), bloom: sx(true, false) }], changes: sx(false, false) }));
    assert(f2.peers =~= f.peers.update(0, r.0));
    assert(f2.q[0] =~= f.q[0].push(r.1.unwrap()));
    assert(f2.q[1] =~= f.q[1]);
    assert(f2.q =~= f.q.update(0, f.q[0].push(r.1.unwrap())));
    assert(sguard(cx_d(), 2, f, cst(16)));
    assert(f2 == sapply(cx_d(), 2, f, cst(16)));
}
// ---- run ----
pub open spec fn cw_at(k: nat) -> FW {
    if k == 0 { cw0() } else
    if k == 1 { cw1() } else
    if k == 2 { cw2() } else
    if k == 3 { cw3() } else
    if k == 4 { cw4() } else
    if k == 5 { cw5() } else
    if k == 6 { cw6() } else
    if k == 7 { cw7() } else
    if k == 8 { cw8() } else
    if k == 9 { cw9() } else
    if k == 10 { cw10() } else
    if k == 11 { cw11() } else
    if k == 12 { cw12() } else
    if k == 13 { cw13() } else
    if k == 14 { cw14() } else
    if k == 15 { cw15() } else
    if k == 16 { cw16() } else
    if k == 17 { cw17() } else { cw0() }
}

// ---- the infinite run: prefix cw0..cw13, then the 4-step cycle cw13 -> cw14 -> cw15 -> cw16 -> cw17 == cw13 ----
proof fn lemma_cx_loop() ensures cw17() == cw13(),
{
    broadcast use bc_closure, bc_heads, bc_missing, sx_contains, sx_eq, sx_union, sx_inter, sx_diff, sx_sub, sx_bounded, cx_closed_b, sx_empty, cx_hts1;
    assert(cw17().peers =~= cw13().peers);
    assert(cw17().q[0] =~= cw13().q[0]);
    assert(cw17().q[1] =~= cw13().q[1]);
    assert(cw17().q =~= cw13().q);
}
pub open spec fn cidx(k: nat) -> nat { if k <= 13 { k } else { (13 + (k - 13) % 4) as nat } }
pub open spec fn cnx(i: nat) -> nat { if i < 16 { (i + 1) as nat } else { 13nat } }
pub open spec fn cws(k: nat) -> FW { cw_at(cidx(k)) }
pub open spec fn csts(k: nat) -> SStep { cst(cidx(k) as int) }
proof fn lemma_cidx_succ(k: nat) ensures cidx(k) <= 16, cidx((k + 1) as nat) == cnx(cidx(k)),
{
    if k >= 13 { assert((k - 13) % 4 < 4); assert(((k + 1) - 13) % 4 == if (k - 13) % 4 < 3 { (k - 13) % 4 + 1 } else { 0 }); }
}
proof fn lemma_cx_step(i: nat)
    requires i <= 16, ensures snext(cx_d(), 2, cw_at(i), cst(i as int), cw_at(cnx(i))),
{
    lemma_cx0(); lemma_cx1(); lemma_cx2(); lemma_cx3(); lemma_cx4(); lemma_cx5(); lemma_cx6(); lemma_cx7(); lemma_cx8();
    lemma_cx9(); lemma_cx10(); lemma_cx11(); lemma_cx12(); lemma_cx13(); lemma_cx14(); lemma_cx15(); lemma_cx16();
    lemma_cx_loop();
}
pub open spec fn consumes(st: SStep, i: int) -> bool {
    match st { SStep::Recv { who, .. } => 1 - who == i, SStep::DropRecv { who, .. } => 1 - who == i, _ => false }
}
proof fn lemma_cx_unequal(i: nat)
    requires i <= 16, ensures cw_at(i).peers[0].doc != cw_at(i).peers[1].doc,
{
    broadcast use sx_eq;
    assert(cw_at(i).peers[0].doc == sx(true, false) || cw_at(i).peers[0].doc == sx(true, true));
}
proof fn lemma_cx_fair(i: nat, q: int)
    requires i <= 16, 0 <= q < 2, cw_at(i).q[q].len() > 0,
    ensures consumes(cst(i as int), q) || consumes(cst(cnx(i) as int), q) || consumes(cst(cnx(cnx(i)) as int), q)
        || consumes(cst(cnx(cnx(cnx(i))) as int), q),
{}

// THEOREM (samod as written, ONE silent drop): there is a connection start (two fresh sync states, empty queues, documents
// {0} and {1}, no dependencies) and an infinite run of session steps such that
//  - every step is a legal session step (snext); the steps are only Gen, Recv (always followed by the same peer's Gen:
//    eager generation) and exactly one DropRecv with touch=false, at step 8 (a change-carrying message vanishes);
//  - the run is fair: whenever a queue is nonempty, one of the next four steps consumes it;
//  - the two documents are different at every point of the run.
pub proof fn theorem_samod_drop_no_liveness()
    ensures
        wf(cx_d(), 2), s_init(cws(0), cx_d(), 2),
        forall|k: nat| #[trigger] snext(cx_d(), 2, cws(k), csts(k), cws((k + 1) as nat)),
        forall|k: nat| #[trigger] cws(k).peers[0].doc != cws(k).peers[1].doc,
        forall|k: nat| (csts(k) is Gen || csts(k) is Recv || (csts(k) is DropRecv && k == 8)),
        forall|k: nat| #[trigger] csts(k) is DropRecv ==> k == 8,
        forall|k: nat| csts(k) is Recv ==> (csts((k + 1) as nat) is Gen && csts((k + 1) as nat)->Gen_who == csts(k)->Recv_who),
        forall|k: nat, q: int| 0 <= q < 2 && #[trigger] cws(k).q[q].len() > 0 ==>
            consumes(csts(k), q) || consumes(csts((k + 1) as nat), q) || consumes(csts((k + 2) as nat), q) || consumes(csts((k + 3) as nat), q),
{
    broadcast use sx_eq, sx_empty, cx_closed_b, sx_bounded;
    assert forall|k: nat| #[trigger] snext(cx_d(), 2, cws(k), csts(k), cws((k + 1) as nat)) by {
        lemma_cidx_succ(k);
        lemma_cx_step(cidx(k));
    }
    assert forall|k: nat| #[trigger] cws(k).peers[0].doc != cws(k).peers[1].doc by { lemma_cidx_succ(k); lemma_cx_unequal(cidx(k)); }
    assert forall|k: nat| #[trigger] csts(k) is DropRecv implies k == 8 by { lemma_cidx_succ(k); }
    assert forall|k: nat| (csts(k) is Gen || csts(k) is Recv || (csts(k) is DropRecv && k == 8)) by { lemma_cidx_succ(k); }
    assert forall|k: nat| csts(k) is Recv implies (csts((k + 1) as nat) is Gen && csts((k + 1) as nat)->Gen_who == csts(k)->Recv_who) by {
        lemma_cidx_succ(k); lemma_cidx_succ((k + 1) as nat);
    }
    assert forall|k: nat, q: int| 0 <= q < 2 && #[trigger] cws(k).q[q].len() > 0 implies
        consumes(csts(k), q) || consumes(csts((k + 1) as nat), q) || consumes(csts((k + 2) as nat), q) || consumes(csts((k + 3) as nat), q) by {
        lemma_cidx_succ(k); lemma_cidx_succ((k + 1) as nat); lemma_cidx_succ((k + 2) as nat); lemma_cidx_succ((k + 3) as nat);
        lemma_cx_fair(cidx(k), q);
    }
    let fw = cws(0);
    assert(fw == cw0());
    assert(s_init(cw0(), cx_d(), 2)) by {
        assert(fw.peers.len() == 2);
        assert forall|i: int| 0 <= i < 2 implies (#[trigger] fw.peers[i] == fresh(fw.peers[i], false) && fw.peers[i].queue == ISet::<int>::empty()
             && closed(cx_d(), fw.peers[i].doc) && bounded(fw.peers[i].doc, 2)) by {
            assert(fw.peers[i] == cw0().peers[i]);
        }
    }
}

}
// =====================================================================================
// Part 18: samod AS WRITTEN (no timeout) never exchanges messages forever. Same transport as part 16 (reliable, in order,
// every receive is followed by a generate), plus local edits, each followed by a generate.
//
// Theorem, in words: once the last local edit is made, only a bounded number of messages can still be delivered; when no
// message is left, the two documents are equal.
// A run starts at a new connection (`start`: a first one, or a reconnect after anything), with both peers sending first or
// one answering the other's first messages all at once (`first`, `solo`). If neither peer ever speaks, there is no run.
// Limits: `total` counts messages on their way; no message may be dropped (part 17 shows
// a stall otherwise), and the sync state is not reset in the middle of a connection (a repeated request, or a permission change).
// A message may carry single changes or the whole saved document with all queued changes (model_base.rs, `whole`).
// Small cases, all orders and Bloom filters, without Verus: python3 longest.py < explore.py
//
// Why. (1) A delivery consumes one message and creates at most one, so the number of messages in flight never grows.
// (2) Nothing is lost, so a change marked "already sent" is at the other peer or in a message on its way (`sentinv`).
// (3) If b has a change that a lacks, then some message on its way is one of (`trk`):
//       stage 3: from b, carrying b's current heads      -> once delivered, a asks for a change it lacks: stage 2
//       stage 2: from a, asking for a change it lacks    -> once delivered, b sends it, or it is already on its way: stage 1
//       stage 1: from b, carrying a change that a lacks  -> once delivered, a lacks one change less (`phi` drops)
// (4) A delivery of any other message brings the tracked message closer to the front, or shortens the other queue (`mu`).
// (5) Once the documents are equal, a message with the current heads gets no reply, and any other gets one reply, which has
//     the current heads (`wt`).
// =====================================================================================
pub mod plain_live {
use super::*;
verus! {
pub open spec fn nneed(d: Deps, n: int, p: Peer) -> ISet<int> { missing(d, n, p.doc, p.queue, opt_set(p.their_heads)) }
// an in-flight peer's latest message, if still queued, asks for what the peer is missing now
pub open spec fn jneed(d: Deps, n: int, fw: FW, y: int) -> bool {
    fw.peers[y].in_flight && fw.q[y].len() > 0 ==> fw.q[y].last().need == nneed(d, n, fw.peers[y])
}
pub open spec fn inq(q: Seq<Msg>, x: int) -> bool { exists|j: int| 0 <= j < q.len() && (#[trigger] q[j]).changes.contains(x) }
// what y believes it has sent is at the other peer or on its way
pub open spec fn sentinv(fw: FW, y: int) -> bool {
    forall|x: int| #[trigger] fw.peers[y].sent_hashes.contains(x) ==>
        fw.peers[1 - y].doc.contains(x) || fw.peers[1 - y].queue.contains(x) || inq(fw.q[y], x)
}
// a message describes its sender's document t at the time of sending
pub open spec fn covers(d: Deps, n: int, m: Msg, t: ISet<int>) -> bool {
    closed(d, t) && bounded(t, n) && heads(d, t) == m.heads && m.have.len() <= 1
    && (forall|x: int| #[trigger] m.need.contains(x) ==> !t.contains(x))
    && (m.have.len() == 1 ==> t.difference(closure(d, n, m.have[0].last_sync)).subset_of(m.have[0].bloom))
}
pub open spec fn minv(d: Deps, n: int, m: Msg) -> bool { exists|t: ISet<int>| covers(d, n, m, t) }
pub open spec fn qinv(d: Deps, n: int, q: Seq<Msg>) -> bool { forall|j: int| 0 <= j < q.len() ==> minv(d, n, #[trigger] q[j]) }
pub open spec fn vinv(d: Deps, n: int, fw: FW) -> bool {
    einv(d, n, fw) && jneed(d, n, fw, 0) && jneed(d, n, fw, 1) && sentinv(fw, 0) && sentinv(fw, 1)
    && qinv(d, n, fw.q[0]) && qinv(d, n, fw.q[1])
}
pub open spec fn total(fw: FW) -> nat { fw.q[0].len() + fw.q[1].len() }

// ---- one generate
proof fn lemma_gen_out(d: Deps, n: int, p: Peer, bloom: ISet<int>)
    requires !must_reset(p), !p.needs_reset, closed(d, p.doc), bounded(p.doc, n),
        p.doc.difference(closure(d, n, p.shared_heads)).subset_of(bloom),
    ensures ({ let r = gen(d, n, p, bloom, false);
        &&& r.0.doc == p.doc && r.0.queue == p.queue && r.0.their_heads == p.their_heads
        &&& r.1 is None ==> r.0 == p
        &&& r.1 is Some ==> r.1.unwrap().heads == heads(d, p.doc) && r.1.unwrap().need == nneed(d, n, p)
            && r.1.unwrap().changes == carries(d, n, p, bloom) && r.0.sent_hashes == p.sent_hashes.union(sends(d, n, p, bloom))
            && send_set(d, n, p).subset_of(r.1.unwrap().changes) && sends(d, n, p, bloom).subset_of(r.1.unwrap().changes)
            && r.0.in_flight && minv(d, n, r.1.unwrap())
    }),
{
    let r = gen(d, n, p, bloom, false);
    lemma_sends(d, n, p, bloom);
    if r.1 is Some {
        let m = r.1.unwrap();
        assert forall|x: int| #[trigger] m.need.contains(x) implies !p.doc.contains(x) by {
            lemma_walk_notin(d, p.doc, p.queue, opt_set(p.their_heads), n as nat, x);
        }
        assert(covers(d, n, m, p.doc));
    }
}
// the state after `who` generates in f1, given what holds before
pub open spec fn cinv(d: Deps, n: int, fw: FW) -> bool {
    fw.peers.len() == 2 && fw.q.len() == 2 && sinv(d, n, abs_w(fw)) && sentinv(fw, 0) && sentinv(fw, 1)
    && qinv(d, n, fw.q[0]) && qinv(d, n, fw.q[1])
}
proof fn lemma_cgen(d: Deps, n: int, f1: FW, who: int, bloom: ISet<int>)
    requires wf(d, n), cinv(d, n, f1), sguard(d, n, f1, SStep::Gen { who, bloom, fake: false }), !f1.peers[who].needs_reset,
    ensures ({ let f2 = sapply(d, n, f1, SStep::Gen { who, bloom, fake: false });
        cinv(d, n, f2) && !must_reset(f1.peers[who])
        && total(f2) <= total(f1) + 1
        && (f2.peers[who].in_flight && !f1.peers[who].in_flight ==> f2.q[who].len() > 0)
        && (f1.peers[who].in_flight ==> f2.peers[who].in_flight)
        && ((!f1.peers[who].in_flight || f1.peers[who].last_sent_heads != heads(d, f1.peers[who].doc)) ==> jneed(d, n, f2, who)) }),
{
    let st = SStep::Gen { who, bloom, fake: false };
    let f2 = sapply(d, n, f1, st);
    let y = 1 - who;
    let p = f1.peers[who];
    assert(abs_w(f1).peers[who] == p);
    lemma_no_reset(d, n, abs_w(f1), who);
    assert(peer_inv(d, n, abs_w(f1), who));
    lemma_sstep(d, n, f1, st, f2);
    lemma_gen_out(d, n, p, bloom);
    let r = gen(d, n, p, bloom, false);
    assert(f2.peers[who] == r.0 && f2.peers[y] == f1.peers[y] && f2.q[y] == f1.q[y]);
    if r.1 is Some {
        let m = r.1.unwrap();
        assert(f2.q[who] == f1.q[who].push(m));
        assert(f2.q[who].last() == m);
        assert forall|j: int| 0 <= j < f2.q[who].len() implies minv(d, n, #[trigger] f2.q[who][j]) by {
            if j < f1.q[who].len() { assert(f2.q[who][j] == f1.q[who][j]); }
        }
        assert forall|x: int| #[trigger] f2.peers[who].sent_hashes.contains(x) implies
            f2.peers[y].doc.contains(x) || f2.peers[y].queue.contains(x) || inq(f2.q[who], x) by {
            if p.sent_hashes.contains(x) {
                if inq(f1.q[who], x) {
                    let j = choose|j: int| 0 <= j < f1.q[who].len() && (#[trigger] f1.q[who][j]).changes.contains(x);
                    assert(f2.q[who][j] == f1.q[who][j]);
                }
            } else { assert(f2.q[who][f1.q[who].len() as int].changes.contains(x)); }
        }
    } else { assert(f2.q[who] == f1.q[who]); }
    assert(sentinv(f2, who) && sentinv(f2, y));
}
// one receive
proof fn lemma_crecv(d: Deps, n: int, fw: FW, who: int, s2: ISet<int>)
    requires wf(d, n), cinv(d, n, fw), sguard(d, n, fw, SStep::Recv { who, s2 }),
    ensures cinv(d, n, ms1(d, n, fw, who, s2)), total(ms1(d, n, fw, who, s2)) == total(fw) - 1,
{
    let y = 1 - who;
    let f1 = ms1(d, n, fw, who, s2);
    lemma_sstep(d, n, fw, SStep::Recv { who, s2 }, f1);
    let m = fw.q[y][0]; let tl = fw.q[y].subrange(1, fw.q[y].len() as int);
    let p = fw.peers[who]; let p1 = recv(d, n, p, m, s2);
    assert(f1.peers[who] == p1 && f1.peers[y] == fw.peers[y] && f1.q[y] == tl && f1.q[who] == fw.q[who]);
    assert forall|j: int| 0 <= j < tl.len() implies minv(d, n, #[trigger] tl[j]) by { assert(tl[j] == fw.q[y][j + 1]); }
    assert forall|x: int| #[trigger] f1.peers[y].sent_hashes.contains(x) implies p1.doc.contains(x) || p1.queue.contains(x) || inq(tl, x) by {
        assert(fw.peers[y].sent_hashes.contains(x));
        if !p.doc.contains(x) && !p.queue.contains(x) {
            let j = choose|j: int| 0 <= j < fw.q[y].len() && (#[trigger] fw.q[y][j]).changes.contains(x);
            if j > 0 { assert(tl[j - 1] == fw.q[y][j]); }
        }
    }
    assert(sentinv(f1, y));
    assert forall|x: int| #[trigger] f1.peers[who].sent_hashes.contains(x) implies f1.peers[y].doc.contains(x) || f1.peers[y].queue.contains(x) || inq(f1.q[who], x) by {
        assert(fw.peers[who].sent_hashes.contains(x));
    }
    assert(sentinv(f1, who));
}
// receive then generate
pub proof fn lemma_vstep(d: Deps, n: int, fw: FW, who: int, s2: ISet<int>, bloom: ISet<int>)
    requires wf(d, n), vinv(d, n, fw), msok(d, n, fw, who, s2, bloom),
    ensures vinv(d, n, ms(d, n, fw, who, s2, bloom)), total(ms(d, n, fw, who, s2, bloom)) <= total(fw),
{
    let y = 1 - who;
    let f1 = ms1(d, n, fw, who, s2); let f2 = ms(d, n, fw, who, s2, bloom);
    lemma_estep(d, n, fw, who, s2, bloom);
    lemma_crecv(d, n, fw, who, s2);
    assert(!f1.peers[who].in_flight && !f1.peers[who].needs_reset);
    lemma_cgen(d, n, f1, who, bloom);
    assert(f2.peers[y] == fw.peers[y] && f2.q[y] == fw.q[y].subrange(1, fw.q[y].len() as int));
    if f2.q[y].len() > 0 { assert(f2.q[y].last() == fw.q[y].last()); }
    assert(jneed(d, n, fw, y));
    assert(jneed(d, n, f2, y));
}
// one or more local changes, then one generate
pub open spec fn eds(d: Deps, n: int, fw: FW, who: int, cs: Seq<int>) -> FW decreases cs.len() {
    if cs.len() == 0 { fw } else { sapply(d, n, eds(d, n, fw, who, cs.drop_last()), SStep::Edit { who, c: cs.last() }) }
}
pub open spec fn edsok(d: Deps, n: int, fw: FW, who: int, cs: Seq<int>) -> bool decreases cs.len() {
    cs.len() == 0 || (edsok(d, n, fw, who, cs.drop_last()) && sguard(d, n, eds(d, n, fw, who, cs.drop_last()), SStep::Edit { who, c: cs.last() }))
}
pub open spec fn ed(d: Deps, n: int, fw: FW, who: int, cs: Seq<int>, bloom: ISet<int>) -> FW {
    sapply(d, n, eds(d, n, fw, who, cs), SStep::Gen { who, bloom, fake: false })
}
pub open spec fn edok(d: Deps, n: int, fw: FW, who: int, cs: Seq<int>, bloom: ISet<int>) -> bool {
    cs.len() > 0 && (who == 0 || who == 1) && edsok(d, n, fw, who, cs) && sguard(d, n, eds(d, n, fw, who, cs), SStep::Gen { who, bloom, fake: false })
}
proof fn lemma_eds(d: Deps, n: int, fw: FW, who: int, cs: Seq<int>)
    requires wf(d, n), cinv(d, n, fw), edsok(d, n, fw, who, cs), who == 0 || who == 1,
    ensures ({ let f1 = eds(d, n, fw, who, cs);
        &&& cinv(d, n, f1) && f1.q == fw.q && f1.peers[1 - who] == fw.peers[1 - who]
        &&& f1.peers[who] == (Peer { doc: f1.peers[who].doc, ..fw.peers[who] })
        &&& fw.peers[who].doc.subset_of(f1.peers[who].doc)
        &&& cs.len() > 0 ==> !f1.peers[who].doc.subset_of(fw.peers[who].doc) }),
    decreases cs.len(),
{
    if cs.len() > 0 {
        let y = 1 - who; let c = cs.last();
        let f0 = eds(d, n, fw, who, cs.drop_last()); let f1 = eds(d, n, fw, who, cs);
        lemma_eds(d, n, fw, who, cs.drop_last());
        lemma_sstep(d, n, f0, SStep::Edit { who, c }, f1);
        let p1 = f1.peers[who];
        assert(p1.doc == f0.peers[who].doc.insert(c) && f1.peers[y] == f0.peers[y] && f1.q == f0.q);
        assert forall|x: int| #[trigger] f1.peers[y].sent_hashes.contains(x) implies p1.doc.contains(x) || p1.queue.contains(x) || inq(f1.q[y], x) by {
            assert(f0.peers[y].sent_hashes.contains(x));
        }
        assert(sentinv(f1, y));
        assert forall|x: int| #[trigger] f1.peers[who].sent_hashes.contains(x) implies f1.peers[y].doc.contains(x) || f1.peers[y].queue.contains(x) || inq(f1.q[who], x) by {
            assert(f0.peers[who].sent_hashes.contains(x));
        }
        assert(sentinv(f1, who));
        assert(p1.doc.contains(c) && !fw.peers[who].doc.contains(c));
    }
}
pub proof fn lemma_vedit(d: Deps, n: int, fw: FW, who: int, cs: Seq<int>, bloom: ISet<int>)
    requires wf(d, n), vinv(d, n, fw), edok(d, n, fw, who, cs, bloom),
    ensures vinv(d, n, ed(d, n, fw, who, cs, bloom)), total(ed(d, n, fw, who, cs, bloom)) <= total(fw) + 1,
{
    let y = 1 - who;
    let f1 = eds(d, n, fw, who, cs); let f2 = ed(d, n, fw, who, cs, bloom);
    lemma_eds(d, n, fw, who, cs);
    let p = fw.peers[who]; let p1 = f1.peers[who];
    assert(peer_inv(d, n, abs_w(fw), who) && peer_inv(d, n, abs_w(f1), who));
    assert(abs_w(fw).peers[who] == p && abs_w(f1).peers[who] == p1);
    assert(quiet(d, n, p));
    lemma_heads_ne(d, n, p.doc, p1.doc);
    assert(p1.last_sent_heads != heads(d, p1.doc));
    lemma_cgen(d, n, f1, who, bloom);
    lemma_gen_quiet(d, n, p1, bloom);
    let r = gen(d, n, p1, bloom, false);
    assert(r.1 is Some);
    assert(f2.peers[who] == r.0 && f2.peers[y] == fw.peers[y] && f2.q[y] == fw.q[y]);
    assert(f2.q[who] == fw.q[who].push(r.1.unwrap()));
    assert(f2.q[who].last() == r.1.unwrap());
    assert(jinv(d, fw, y) && quiet(d, n, fw.peers[y]) && jneed(d, n, fw, y));
    assert(jinv(d, f2, who) && jinv(d, f2, y) && jneed(d, n, f2, y));
    assert forall|i: int| 0 <= i < 2 implies !(#[trigger] f2.peers[i]).needs_reset && quiet(d, n, f2.peers[i]) && jinv(d, f2, i) by {
        if i == who { } else { assert(i == y); }
    }
}

// ---- progress
proof fn lemma_phi_same(d: Deps, n: int, w: World, w2: World)
    requires n >= 0, sinv(d, n, w), sinv(d, n, w2), rel(w, w2), phi(n, w2) == phi(n, w),
    ensures forall|i: int| 0 <= i < 2 ==> (#[trigger] w2.peers[i]).doc == w.peers[i].doc,
        forall|i: int| 0 <= i < 2 ==> #[trigger] rset(w2, i) == rset(w, i),
{
    let k = n as nat;
    assert(rel_i(w, w2, 0) && rel_i(w, w2, 1));
    cnt_mono(gset(w2, 0), gset(w, 0), k); cnt_mono(gset(w2, 1), gset(w, 1), k);
    cnt_mono(rset(w2, 0), rset(w, 0), k); cnt_mono(rset(w2, 1), rset(w, 1), k);
    cnt_eq(gset(w2, 0), gset(w, 0), k); cnt_eq(gset(w2, 1), gset(w, 1), k);
    cnt_eq(rset(w2, 0), rset(w, 0), k); cnt_eq(rset(w2, 1), rset(w, 1), k);
    assert(peer_inv(d, n, w, 0) && peer_inv(d, n, w, 1));
    assert forall|i: int| 0 <= i < 2 implies (#[trigger] w2.peers[i]).doc == w.peers[i].doc by {
        assert(rel_i(w, w2, i));
        assert forall|x: int| w2.peers[i].doc.contains(x) implies w.peers[i].doc.contains(x) by {
            if !w.peers[i].doc.contains(x) {
                assert(w.peers[1 - i].doc.contains(x));
                assert(gset(w, i).contains(x) && !gset(w2, i).contains(x));
                assert(0 <= x < n);
            }
        }
        assert(w2.peers[i].doc =~= w.peers[i].doc);
    }
    assert forall|i: int| 0 <= i < 2 implies #[trigger] rset(w2, i) == rset(w, i) by {
        assert(rel_i(w, w2, i));
        assert forall|x: int| rset(w, i).contains(x) implies rset(w2, i).contains(x) by { assert(0 <= x < n); }
        assert(rset(w2, i) =~= rset(w, i));
    }
}
// changes that b = 1 - a has and a has neither applied nor queued
pub open spec fn lacks(fw: FW, a: int) -> ISet<int> { rset(abs_w(fw), a) }
pub open spec fn asks(fw: FW, a: int, m: Msg) -> bool { exists|x: int| #[trigger] m.need.contains(x) && lacks(fw, a).contains(x) }
pub open spec fn brings(fw: FW, a: int, m: Msg) -> bool { exists|x: int| #[trigger] m.changes.contains(x) && lacks(fw, a).contains(x) }
// the queue that holds the tracked message: from b in stages 1 and 3, from a in stage 2
pub open spec fn own(a: int, s: int) -> int { if s == 2 { a } else { 1 - a } }
pub open spec fn trk(d: Deps, fw: FW, a: int, s: int, i: int) -> bool {
    1 <= s <= 3 && 0 <= i < fw.q[own(a, s)].len()
    && ({ let m = fw.q[own(a, s)][i];
          if s == 1 { brings(fw, a, m) } else if s == 2 { asks(fw, a, m) } else { m.heads == heads(d, fw.peers[1 - a].doc) } })
}
pub open spec fn mu(t: nat, fw: FW, a: int, s: int, i: int) -> int { (2 * t + 1) * s + 2 * i + fw.q[1 - own(a, s)].len() }

// if a lacks something of b, a tracked message exists
proof fn lemma_trk_exists(d: Deps, n: int, fw: FW, a: int)
    requires wf(d, n), vinv(d, n, fw), 0 <= a < 2, !fw.peers[1 - a].doc.subset_of(fw.peers[a].doc),
    ensures exists|s: int, i: int| trk(d, fw, a, s, i),
{
    let b = 1 - a; let w = abs_w(fw);
    let pa = fw.peers[a]; let pb = fw.peers[b];
    assert(w.peers[a] == pa && w.peers[b] == pb);
    lemma_not_known(d, n, w, a);
    assert(quiet(d, n, pb) && quiet(d, n, pa) && jinv(d, fw, b) && jneed(d, n, fw, a));
    assert(pb.in_flight);
    if fw.q[b].len() > 0 {
        let i = fw.q[b].len() - 1;
        assert(fw.q[b][i] == fw.q[b].last());
        assert(trk(d, fw, a, 3, i));
    } else {
        assert(pa.their_heads == Some(heads(d, pb.doc)));
        assert(peer_inv(d, n, w, a) && peer_inv(d, n, w, b) && xinv_p(d, n, w, a));
        lemma_heads_ne(d, n, pa.doc, pb.doc);
        assert(pa.in_flight);
        assert(fw.q[a].len() > 0);
        lemma_exists_missing(d, n, pa.doc, pa.queue, pb.doc);
        let x = choose|x: int| missing(d, n, pa.doc, pa.queue, heads(d, pb.doc)).contains(x) && pb.doc.contains(x) && !pa.doc.contains(x) && !pa.queue.contains(x);
        let i = fw.q[a].len() - 1;
        assert(fw.q[a][i] == fw.q[a].last());
        assert(fw.q[a][i].need.contains(x) && lacks(fw, a).contains(x));
        assert(trk(d, fw, a, 2, i));
    }
}
// a delivery either brings a peer something it lacked, or moves the tracked message on
proof fn lemma_trk_step(d: Deps, n: int, fw: FW, who: int, s2: ISet<int>, bloom: ISet<int>, a: int, s: int, i: int, t: nat)
    requires wf(d, n), vinv(d, n, fw), msok(d, n, fw, who, s2, bloom), 0 <= a < 2, trk(d, fw, a, s, i), total(fw) <= t,
        !fw.peers[1 - a].doc.subset_of(fw.peers[a].doc),
        phi(n, abs_w(ms(d, n, fw, who, s2, bloom))) == phi(n, abs_w(fw)),
    ensures exists|s1: int, i1: int| trk(d, ms(d, n, fw, who, s2, bloom), a, s1, i1)
        && #[trigger] mu(t, ms(d, n, fw, who, s2, bloom), a, s1, i1) < mu(t, fw, a, s, i),
{
    let b = 1 - a; let y = 1 - who; let o = own(a, s);
    let f1 = ms1(d, n, fw, who, s2); let f2 = ms(d, n, fw, who, s2, bloom);
    let w = abs_w(fw); let w2 = abs_w(f2);
    lemma_estep(d, n, fw, who, s2, bloom);
    lemma_vstep(d, n, fw, who, s2, bloom);
    lemma_phi_same(d, n, w, w2);
    lemma_crecv(d, n, fw, who, s2);
    let p = fw.peers[who]; let m = fw.q[y][0];
    let p1 = recv(d, n, p, m, s2);
    assert(f1.peers[who] == p1);
    assert(!p1.in_flight && !p1.needs_reset);
    assert(peer_inv(d, n, abs_w(f1), who) && abs_w(f1).peers[who] == p1);
    lemma_no_reset(d, n, abs_w(f1), who);
    lemma_gen_out(d, n, p1, bloom);
    let r = gen(d, n, p1, bloom, false);
    let tl = fw.q[y].subrange(1, fw.q[y].len() as int);
    assert(f2.peers[who] == r.0 && f2.peers[y] == fw.peers[y] && f2.q[y] == tl);
    assert(f2.q[who] == match r.1 { Some(m2) => fw.q[who].push(m2), None => fw.q[who] });
    assert(w2.peers[0] == f2.peers[0] && w2.peers[1] == f2.peers[1] && w.peers[0] == fw.peers[0] && w.peers[1] == fw.peers[1]);
    assert(f2.peers[a].doc == fw.peers[a].doc && f2.peers[b].doc == fw.peers[b].doc);
    assert(lacks(f2, a) == lacks(fw, a));
    let mt = fw.q[o][i];
    if y != o {
        // the other queue got shorter; the tracked message stays where it is
        assert(who == o);
        assert(f2.q[o][i] == mt);
        assert(trk(d, f2, a, s, i));
        assert(mu(t, f2, a, s, i) < mu(t, fw, a, s, i));
    } else if i > 0 {
        assert(f2.q[o][i - 1] == mt);
        assert(trk(d, f2, a, s, i - 1));
        assert(mu(t, f2, a, s, i - 1) < mu(t, fw, a, s, i));
    } else if s == 1 {
        assert(who == a && mt == m);
        let x = choose|x: int| #[trigger] m.changes.contains(x) && lacks(fw, a).contains(x);
        assert(p1.doc.contains(x) || p1.queue.contains(x));
        assert(!lacks(f2, a).contains(x));
        assert(false);
    } else if s == 3 {
        assert(who == a && mt == m);
        let pb = fw.peers[b];
        assert(p1.their_heads == Some(heads(d, pb.doc)));
        assert(p1.doc == fw.peers[a].doc);
        assert(peer_inv(d, n, w, a) && peer_inv(d, n, w, b) && xinv_p(d, n, abs_w(f1), a));
        lemma_heads_ne(d, n, p1.doc, pb.doc);
        assert(r.1 is Some);
        lemma_exists_missing(d, n, p1.doc, p1.queue, pb.doc);
        let x = choose|x: int| missing(d, n, p1.doc, p1.queue, heads(d, pb.doc)).contains(x) && pb.doc.contains(x) && !p1.doc.contains(x) && !p1.queue.contains(x);
        let j = fw.q[a].len() as int;
        assert(f2.q[a][j] == r.1.unwrap());
        assert(f2.q[a][j].need.contains(x) && lacks(f2, a).contains(x));
        assert(trk(d, f2, a, 2, j));
        assert(mu(t, f2, a, 2, j) < mu(t, fw, a, 3, 0)) by (nonlinear_arith)
            requires mu(t, f2, a, 2, j) == (2 * t + 1) * 2 + 2 * j + f2.q[b].len(), mu(t, fw, a, 3, 0) == (2 * t + 1) * 3 + fw.q[a].len(),
                j == fw.q[a].len(), f2.q[b].len() == fw.q[b].len() - 1, fw.q[a].len() + fw.q[b].len() <= t;
    } else {
        assert(s == 2 && who == b && mt == m);
        let x = choose|x: int| #[trigger] m.need.contains(x) && lacks(fw, a).contains(x);
        assert(p1.their_need == Some(m.need) && p1.their_have == Some(m.have));
        assert(p1.doc.contains(x));
        assert(hashes_to_send(d, n, p1.doc, m.have, m.need).contains(x));
        let j: int;
        if p1.sent_hashes.contains(x) {
            assert(p.sent_hashes.contains(x));
            assert(sentinv(fw, b));
            assert(!fw.peers[a].doc.contains(x) && !fw.peers[a].queue.contains(x));
            j = choose|j: int| 0 <= j < fw.q[b].len() && (#[trigger] fw.q[b][j]).changes.contains(x);
            assert(f2.q[b][j] == fw.q[b][j]);
        } else {
            assert(send_set(d, n, p1).contains(x));
            assert(r.1 is Some);
            j = fw.q[b].len() as int;
            assert(f2.q[b][j] == r.1.unwrap());
        }
        assert(f2.q[b][j].changes.contains(x) && lacks(f2, a).contains(x));
        assert(trk(d, f2, a, 1, j));
        assert(mu(t, f2, a, 1, j) < mu(t, fw, a, 2, 0)) by (nonlinear_arith)
            requires mu(t, f2, a, 1, j) == (2 * t + 1) * 1 + 2 * j + f2.q[a].len(), mu(t, fw, a, 2, 0) == (2 * t + 1) * 2 + fw.q[b].len(),
                j <= fw.q[b].len(), f2.q[a].len() == fw.q[a].len() - 1, fw.q[a].len() + fw.q[b].len() <= t;
    }
}

// ---- runs: every step is one delivery (receive, then generate)
pub open spec fn dstep(d: Deps, n: int, fw: FW, fw2: FW) -> bool {
    exists|who: int, s2: ISet<int>, bloom: ISet<int>| #![trigger ms(d, n, fw, who, s2, bloom)] msok(d, n, fw, who, s2, bloom) && fw2 == ms(d, n, fw, who, s2, bloom)
}
pub open spec fn dok(d: Deps, n: int, ws: Seq<FW>, i: int) -> bool { dstep(d, n, ws[i], ws[i + 1]) }
pub open spec fn drun(d: Deps, n: int, ws: Seq<FW>) -> bool {
    ws.len() > 0 && forall|i: int| 0 <= i < ws.len() - 1 ==> #[trigger] dok(d, n, ws, i)
}
pub open spec fn same(fw: FW) -> bool { fw.peers[0].doc == fw.peers[1].doc }
proof fn lemma_dstep(d: Deps, n: int, fw: FW, fw2: FW)
    requires wf(d, n), vinv(d, n, fw), dstep(d, n, fw, fw2),
    ensures vinv(d, n, fw2), rel(abs_w(fw), abs_w(fw2)), total(fw2) <= total(fw), phi(n, abs_w(fw2)) <= phi(n, abs_w(fw)),
        same(fw) ==> same(fw2) && fw2.peers[0].doc == fw.peers[0].doc,
{
    let (who, s2, bloom) = choose|who: int, s2: ISet<int>, bloom: ISet<int>| #![trigger ms(d, n, fw, who, s2, bloom)] msok(d, n, fw, who, s2, bloom) && fw2 == ms(d, n, fw, who, s2, bloom);
    lemma_vstep(d, n, fw, who, s2, bloom);
    lemma_estep(d, n, fw, who, s2, bloom);
    let w = abs_w(fw); let w2 = abs_w(fw2);
    lemma_phi_le(n, w, w2);
    if same(fw) {
        assert(rel_i(w, w2, 0) && rel_i(w, w2, 1));
        assert(w.peers[0].doc == w.peers[1].doc);
        assert(w2.peers[0].doc =~= w.peers[0].doc);
        assert(w2.peers[1].doc =~= w.peers[0].doc);
    }
}
// a peer that lacks something
pub open spec fn behind(fw: FW) -> int { if !fw.peers[1].doc.subset_of(fw.peers[0].doc) { 0 } else { 1 } }
proof fn lemma_behind(fw: FW) requires !same(fw) ensures !fw.peers[1 - behind(fw)].doc.subset_of(fw.peers[behind(fw)].doc) {
    if fw.peers[1].doc.subset_of(fw.peers[0].doc) && fw.peers[0].doc.subset_of(fw.peers[1].doc) { assert(fw.peers[0].doc =~= fw.peers[1].doc); }
}
// a run through states with different documents is short
proof fn lemma_differ_short(d: Deps, n: int, ws: Seq<FW>, t: nat, s: int, i: int)
    requires wf(d, n), drun(d, n, ws), vinv(d, n, ws[0]), total(ws[0]) <= t,
        forall|j: int| 0 <= j < ws.len() ==> !same(#[trigger] ws[j]),
        trk(d, ws[0], behind(ws[0]), s, i),
    ensures ws.len() - 1 <= 4 * (2 * t + 1) * phi(n, abs_w(ws[0])) + mu(t, ws[0], behind(ws[0]), s, i),
    decreases ws.len(),
{
    let c = 4 * (2 * t + 1);
    let f = ws[0]; let a = behind(f);
    let p0 = phi(n, abs_w(f)) as int; let m0 = mu(t, f, a, s, i);
    assert(m0 >= 0 && c * p0 >= 0) by (nonlinear_arith)
        requires m0 == (2 * t + 1) * s + 2 * i + f.q[1 - own(a, s)].len(), s >= 1, i >= 0, c == 4 * (2 * t + 1), p0 >= 0;
    if ws.len() > 1 {
        let f2 = ws[1]; let ws2 = ws.subrange(1, ws.len() as int);
        assert(dok(d, n, ws, 0));
        lemma_dstep(d, n, f, f2);
        assert(ws2[0] == f2);
        assert forall|j: int| 0 <= j < ws2.len() - 1 implies #[trigger] dok(d, n, ws2, j) by { assert(dok(d, n, ws, j + 1)); assert(ws2[j] == ws[j + 1] && ws2[j + 1] == ws[j + 1 + 1]); }
        assert forall|j: int| 0 <= j < ws2.len() implies !same(#[trigger] ws2[j]) by { assert(ws2[j] == ws[j + 1]); }
        assert(!same(ws[0]) && !same(ws[1]));
        lemma_behind(f); lemma_behind(f2);
        let a2 = behind(f2); let p2 = phi(n, abs_w(f2)) as int;
        if p2 == p0 {
            let (who, s2, bloom) = choose|who: int, s2: ISet<int>, bloom: ISet<int>| #![trigger ms(d, n, f, who, s2, bloom)] msok(d, n, f, who, s2, bloom) && f2 == ms(d, n, f, who, s2, bloom);
            lemma_trk_step(d, n, f, who, s2, bloom, a, s, i, t);
            lemma_phi_same(d, n, abs_w(f), abs_w(f2));
            assert(abs_w(f).peers[0].doc == abs_w(f2).peers[0].doc && abs_w(f).peers[1].doc == abs_w(f2).peers[1].doc);
            assert(a2 == a);
            let (s1, i1) = choose|s1: int, i1: int| trk(d, f2, a, s1, i1) && #[trigger] mu(t, f2, a, s1, i1) < mu(t, f, a, s, i);
            lemma_differ_short(d, n, ws2, t, s1, i1);
        } else {
            lemma_trk_exists(d, n, f2, a2);
            let (s1, i1) = choose|s1: int, i1: int| trk(d, f2, a2, s1, i1);
            lemma_differ_short(d, n, ws2, t, s1, i1);
            let m2 = mu(t, f2, a2, s1, i1);
            lemma_mu_small(d, f2, a2, s1, i1, t);
            assert(c * p2 + m2 + 1 <= c * p0) by (nonlinear_arith) requires p2 <= p0 - 1, m2 < c, c > 0;
        }
    }
}
proof fn lemma_mu_small(d: Deps, fw: FW, a: int, s: int, i: int, t: nat)
    requires 0 <= a < 2, trk(d, fw, a, s, i), total(fw) <= t, ensures 0 <= mu(t, fw, a, s, i) < 4 * (2 * t + 1),
{
    let l = 2 * i + fw.q[1 - own(a, s)].len();
    assert(0 <= l < 2 * t + 1);
    assert((2 * t + 1) * s <= (2 * t + 1) * 3) by (nonlinear_arith) requires s <= 3, t >= 0;
    assert((2 * t + 1) * s >= 0) by (nonlinear_arith) requires s >= 1, t >= 0;
}

// ---- once the documents are equal, the exchange dies out
pub open spec fn w1(m: Msg, h: ISet<int>) -> nat { if m.heads == h { 1 } else { 2 } }
pub open spec fn wt(q: Seq<Msg>, h: ISet<int>) -> nat decreases q.len() {
    if q.len() == 0 { 0 } else { w1(q.last(), h) + wt(q.drop_last(), h) }
}
proof fn lemma_wt_tail(q: Seq<Msg>, h: ISet<int>) requires q.len() > 0
    ensures wt(q, h) == w1(q[0], h) + wt(q.subrange(1, q.len() as int), h) decreases q.len(),
{
    let tl = q.subrange(1, q.len() as int);
    if q.len() == 1 { assert(wt(q.drop_last(), h) == 0); assert(tl.len() == 0); } else {
        lemma_wt_tail(q.drop_last(), h);
        assert(q.drop_last().subrange(1, q.len() - 1) =~= tl.drop_last());
        assert(tl.last() == q.last());
    }
}
proof fn lemma_wt_le(q: Seq<Msg>, h: ISet<int>) ensures wt(q, h) <= 2 * q.len() decreases q.len() {
    if q.len() > 0 { lemma_wt_le(q.drop_last(), h); }
}
pub open spec fn wts(d: Deps, fw: FW) -> nat { wt(fw.q[0], heads(d, fw.peers[0].doc)) + wt(fw.q[1], heads(d, fw.peers[0].doc)) }
proof fn lemma_same_step(d: Deps, n: int, fw: FW, fw2: FW)
    requires wf(d, n), vinv(d, n, fw), dstep(d, n, fw, fw2), same(fw),
    ensures wts(d, fw2) < wts(d, fw),
{
    let (who, s2, bloom) = choose|who: int, s2: ISet<int>, bloom: ISet<int>| #![trigger ms(d, n, fw, who, s2, bloom)] msok(d, n, fw, who, s2, bloom) && fw2 == ms(d, n, fw, who, s2, bloom);
    lemma_dstep(d, n, fw, fw2);
    let y = 1 - who; let h = heads(d, fw.peers[0].doc);
    let f1 = ms1(d, n, fw, who, s2);
    lemma_crecv(d, n, fw, who, s2);
    let p = fw.peers[who]; let m = fw.q[y][0]; let p1 = recv(d, n, p, m, s2);
    assert(f1.peers[who] == p1 && abs_w(f1).peers[who] == p1);
    assert(peer_inv(d, n, abs_w(f1), who));
    lemma_no_reset(d, n, abs_w(f1), who);
    lemma_gen_out(d, n, p1, bloom);
    let r = gen(d, n, p1, bloom, false);
    let tl = fw.q[y].subrange(1, fw.q[y].len() as int);
    assert(fw2.peers[who] == r.0 && fw2.q[y] == tl);
    assert(fw2.q[who] == match r.1 { Some(m2) => fw.q[who].push(m2), None => fw.q[who] });
    assert(p1.doc == fw.peers[0].doc) by { assert(fw2.peers[who].doc == p1.doc); }
    lemma_wt_tail(fw.q[y], h);
    if r.1 is Some {
        let m2 = r.1.unwrap();
        assert(fw2.q[who].drop_last() =~= fw.q[who]);
        assert(fw2.q[who].last() == m2);
        assert(m2.heads == h);
        if m.heads == h {
            // m describes the common document, so there is nothing to answer
            assert(minv(d, n, m));
            let u = choose|u: ISet<int>| covers(d, n, m, u);
            lemma_heads_determine(d, n, u, p1.doc);
            assert(quiet(d, n, p));
            assert(p1.last_sent_heads == h);
            assert(send_set(d, n, p1) =~= ISet::<int>::empty()) by { lemma_nothing_to_send(d, n, p1.doc, m); }
            assert(p1.their_heads == Some(h) && p1.have_responded);
            lemma_sends(d, n, p1, bloom);
            if whole(d, n, p1, bloom) {
                let e = ISet::<int>::empty();
                assert(h == e); assert(heads(d, e) =~= e);
                lemma_heads_determine(d, n, p1.doc, e);
            }
            assert(sends(d, n, p1, bloom) =~= ISet::<int>::empty());
            assert(false);
        }
    }
}
proof fn lemma_nothing_to_send(d: Deps, n: int, s: ISet<int>, m: Msg)
    requires covers(d, n, m, s), ensures hashes_to_send(d, n, s, m.have, m.need) == ISet::<int>::empty(),
{
    let e = hashes_to_send(d, n, s, m.have, m.need);
    if m.have.len() == 1 {
        assert(all_last_sync(m.have) =~= m.have[0].last_sync) by {
            assert forall|x: int| m.have[0].last_sync.contains(x) implies all_last_sync(m.have).contains(x) by { assert(m.have[0].last_sync.contains(x)); }
        }
    }
    assert(e =~= ISet::<int>::empty());
}
proof fn lemma_same_short(d: Deps, n: int, ws: Seq<FW>)
    requires wf(d, n), drun(d, n, ws), vinv(d, n, ws[0]), same(ws[0]),
    ensures ws.len() - 1 <= wts(d, ws[0]), same(ws.last()),
    decreases ws.len(),
{
    if ws.len() > 1 {
        let ws2 = ws.subrange(1, ws.len() as int);
        assert(dok(d, n, ws, 0));
        lemma_dstep(d, n, ws[0], ws[1]);
        lemma_same_step(d, n, ws[0], ws[1]);
        assert forall|j: int| 0 <= j < ws2.len() - 1 implies #[trigger] dok(d, n, ws2, j) by { assert(dok(d, n, ws, j + 1)); assert(ws2[j] == ws[j + 1] && ws2[j + 1] == ws[j + 1 + 1]); }
        assert(ws2[0] == ws[1] && ws2.last() == ws.last());
        lemma_same_short(d, n, ws2);
    }
}

// ---- the start of a connection: both sync states fresh, nothing in flight. The documents are any documents the session
// invariant allows, and a peer may still hold queued changes from an earlier connection.
pub open spec fn start(d: Deps, n: int, fw: FW) -> bool {
    fw.peers.len() == 2 && fw.q.len() == 2 && fw.q[0].len() == 0 && fw.q[1].len() == 0 && sinv(d, n, abs_w(fw))
    && fw.peers[0] == fresh(fw.peers[0], false) && fw.peers[1] == fresh(fw.peers[1], false)
}
proof fn lemma_start(d: Deps, n: int, fw: FW, ba: ISet<int>, bb: ISet<int>)
    requires wf(d, n), start(d, n, fw), ginit_ok(d, n, fw, ba, bb),
    ensures einv(d, n, ginit(d, n, fw, ba, bb)), cinv(d, n, fw),
{
    assert(cinv(d, n, fw));
    let f1 = gi1(d, n, fw, ba); let f2 = ginit(d, n, fw, ba, bb);
    lemma_sstep(d, n, fw, SStep::Gen { who: 0, bloom: ba, fake: false }, f1);
    lemma_sstep(d, n, f1, SStep::Gen { who: 1, bloom: bb, fake: false }, f2);
    let p0 = fw.peers[0]; let p1 = fw.peers[1];
    lemma_gen_quiet(d, n, p0, ba); lemma_gen_quiet(d, n, p1, bb);
    let r0 = gen(d, n, p0, ba, false); let r1 = gen(d, n, p1, bb, false);
    assert(r0.1 is Some && r1.1 is Some);
    assert(f1.peers[1] == p1);
    assert(f2.peers[0] == r0.0 && f2.peers[1] == r1.0);
    assert(f2.q[0] == fw.q[0].push(r0.1.unwrap()) && f2.q[1] == fw.q[1].push(r1.1.unwrap()));
    assert(f2.q[0].last() == r0.1.unwrap() && f2.q[1].last() == r1.1.unwrap());
    assert forall|i: int| 0 <= i < 2 implies !(#[trigger] f2.peers[i]).needs_reset && quiet(d, n, f2.peers[i]) && jinv(d, f2, i) by {}
}
// the other way a connection begins: `a` speaks first, and may edit and send again k times while the other peer is silent
// (it has nothing to say yet, or its permission check is still running). The other peer then takes all messages that have
// arrived, one after the other, and gives a single answer.
pub open spec fn gia(d: Deps, n: int, fw: FW, a: int, ba: ISet<int>) -> FW { sapply(d, n, fw, SStep::Gen { who: a, bloom: ba, fake: false }) }
pub open spec fn gia_ok(d: Deps, n: int, fw: FW, a: int, ba: ISet<int>) -> bool { sguard(d, n, fw, SStep::Gen { who: a, bloom: ba, fake: false }) }
pub open spec fn solo(d: Deps, n: int, fw: FW, a: int, k: nat) -> bool decreases k {
    if k == 0 {
        exists|fw0: FW, ba: ISet<int>| (a == 0 || a == 1) && start(d, n, fw0) && #[trigger] gia_ok(d, n, fw0, a, ba) && fw == gia(d, n, fw0, a, ba)
    } else {
        exists|f1: FW| solo(d, n, f1, a, (k - 1) as nat) && #[trigger] solo_edit(d, n, f1, a, fw)
    }
}
pub open spec fn solo_edit(d: Deps, n: int, f1: FW, a: int, fw: FW) -> bool {
    exists|cs: Seq<int>, bloom: ISet<int>| #[trigger] edok(d, n, f1, a, cs, bloom) && fw == ed(d, n, f1, a, cs, bloom)
}
// who receives ss.len() messages without answering
pub open spec fn rcvs(d: Deps, n: int, fw: FW, who: int, ss: Seq<ISet<int>>) -> FW decreases ss.len() {
    if ss.len() == 0 { fw } else { ms1(d, n, rcvs(d, n, fw, who, ss.drop_last()), who, ss.last()) }
}
pub open spec fn rcvsok(d: Deps, n: int, fw: FW, who: int, ss: Seq<ISet<int>>) -> bool decreases ss.len() {
    ss.len() == 0 || (rcvsok(d, n, fw, who, ss.drop_last()) && sguard(d, n, rcvs(d, n, fw, who, ss.drop_last()), SStep::Recv { who, s2: ss.last() }))
}
pub open spec fn lone_ok(d: Deps, n: int, fw: FW, a: int, ss: Seq<ISet<int>>, bb: ISet<int>) -> bool {
    ss.len() == fw.q[a].len() && rcvsok(d, n, fw, 1 - a, ss) && sguard(d, n, rcvs(d, n, fw, 1 - a, ss), SStep::Gen { who: 1 - a, bloom: bb, fake: false })
}
pub open spec fn lone(d: Deps, n: int, fw: FW, a: int, ss: Seq<ISet<int>>, bb: ISet<int>) -> FW {
    sapply(d, n, rcvs(d, n, fw, 1 - a, ss), SStep::Gen { who: 1 - a, bloom: bb, fake: false })
}
// a has spoken, b = 1 - a has not
pub open spec fn soloinv(d: Deps, n: int, fw: FW, a: int) -> bool {
    let pa = fw.peers[a]; let pb = fw.peers[1 - a];
    cinv(d, n, fw) && fw.q[a].len() > 0 && fw.q[1 - a].len() == 0
    && fw.q[a].last().heads == heads(d, pa.doc) && jneed(d, n, fw, a) && pa.in_flight && !pa.needs_reset && quiet(d, n, pa)
    && !pb.needs_reset && !pb.in_flight && !pb.have_responded
}
proof fn lemma_solo(d: Deps, n: int, fw: FW, a: int, k: nat)
    requires wf(d, n), solo(d, n, fw, a, k), ensures soloinv(d, n, fw, a), a == 0 || a == 1, decreases k,
{
    let b = 1 - a;
    if k == 0 {
        let (fw0, ba) = choose|fw0: FW, ba: ISet<int>| (a == 0 || a == 1) && start(d, n, fw0) && #[trigger] gia_ok(d, n, fw0, a, ba) && fw == gia(d, n, fw0, a, ba);
        assert(cinv(d, n, fw0));
        let pa = fw0.peers[a]; let pb = fw0.peers[b];
        assert(!pa.needs_reset && !pb.needs_reset && !pa.in_flight);
        lemma_cgen(d, n, fw0, a, ba);
        lemma_gen_quiet(d, n, pa, ba);
        let ra = gen(d, n, pa, ba, false);
        assert(ra.1 is Some);
        assert(fw.peers[a] == ra.0 && fw.peers[b] == pb && fw.q[b] == fw0.q[b]);
        assert(fw.q[a] == fw0.q[a].push(ra.1.unwrap()));
        assert(fw.q[a].last() == ra.1.unwrap());
    } else {
        reveal_with_fuel(solo, 2);
        let f0 = choose|f1: FW| solo(d, n, f1, a, (k - 1) as nat) && #[trigger] solo_edit(d, n, f1, a, fw);
        lemma_solo(d, n, f0, a, (k - 1) as nat);
        let (cs, bloom) = choose|cs: Seq<int>, bloom: ISet<int>| #[trigger] edok(d, n, f0, a, cs, bloom) && fw == ed(d, n, f0, a, cs, bloom);
        let f1 = eds(d, n, f0, a, cs);
        lemma_eds(d, n, f0, a, cs);
        let p = f0.peers[a]; let p1 = f1.peers[a];
        assert(peer_inv(d, n, abs_w(f0), a) && peer_inv(d, n, abs_w(f1), a));
        assert(abs_w(f0).peers[a] == p && abs_w(f1).peers[a] == p1);
        lemma_heads_ne(d, n, p.doc, p1.doc);
        assert(p1.last_sent_heads != heads(d, p1.doc));
        lemma_cgen(d, n, f1, a, bloom);
        lemma_gen_quiet(d, n, p1, bloom);
        let r = gen(d, n, p1, bloom, false);
        assert(r.1 is Some);
        assert(fw.peers[a] == r.0 && fw.peers[b] == f0.peers[b] && fw.q[b] == f0.q[b]);
        assert(fw.q[a] == f0.q[a].push(r.1.unwrap()));
        assert(fw.q[a].last() == r.1.unwrap());
    }
}
proof fn lemma_rcvs(d: Deps, n: int, fw: FW, who: int, ss: Seq<ISet<int>>)
    requires wf(d, n), cinv(d, n, fw), rcvsok(d, n, fw, who, ss), who == 0 || who == 1, ss.len() <= fw.q[1 - who].len(),
        !fw.peers[who].needs_reset, !fw.peers[who].in_flight, !fw.peers[who].have_responded,
    ensures ({ let f1 = rcvs(d, n, fw, who, ss); let y = 1 - who;
        &&& cinv(d, n, f1) && f1.peers[y] == fw.peers[y] && f1.q[who] == fw.q[who]
        &&& f1.q[y] == fw.q[y].subrange(ss.len() as int, fw.q[y].len() as int)
        &&& !f1.peers[who].needs_reset && !f1.peers[who].in_flight && !f1.peers[who].have_responded
        &&& ss.len() > 0 ==> f1.peers[who].their_heads == Some(fw.q[y][ss.len() - 1].heads) }),
    decreases ss.len(),
{
    let y = 1 - who; let k = ss.len() as int; let l = fw.q[y].len() as int;
    if k == 0 { assert(fw.q[y].subrange(0, l) =~= fw.q[y]); } else {
        let f0 = rcvs(d, n, fw, who, ss.drop_last()); let f1 = rcvs(d, n, fw, who, ss);
        lemma_rcvs(d, n, fw, who, ss.drop_last());
        lemma_crecv(d, n, f0, who, ss.last());
        let m = f0.q[y][0];
        assert(m == fw.q[y][k - 1]);
        assert(f1.peers[who] == recv(d, n, f0.peers[who], m, ss.last()) && f1.peers[y] == f0.peers[y] && f1.q[who] == f0.q[who]);
        assert(f1.q[y] == f0.q[y].subrange(1, f0.q[y].len() as int));
        assert(f1.q[y] =~= fw.q[y].subrange(k, l));
    }
}
proof fn lemma_lone(d: Deps, n: int, f1: FW, a: int, k: nat, ss: Seq<ISet<int>>, bb: ISet<int>)
    requires wf(d, n), solo(d, n, f1, a, k), lone_ok(d, n, f1, a, ss, bb),
    ensures vinv(d, n, lone(d, n, f1, a, ss, bb)), total(lone(d, n, f1, a, ss, bb)) <= 2,
{
    let b = 1 - a;
    lemma_solo(d, n, f1, a, k);
    let f2 = rcvs(d, n, f1, b, ss); let f3 = lone(d, n, f1, a, ss, bb);
    lemma_rcvs(d, n, f1, b, ss);
    let p2 = f2.peers[b];
    assert(f1.q[a].last() == f1.q[a][ss.len() - 1]);
    assert(p2.their_heads == Some(heads(d, f1.peers[a].doc)));
    assert(f2.q[a].len() == 0 && f2.q[b].len() == 0);
    lemma_cgen(d, n, f2, b, bb);
    lemma_gen_quiet(d, n, p2, bb);
    let rb = gen(d, n, p2, bb, false);
    assert(rb.1 is Some);
    assert(f3.peers[b] == rb.0 && f3.peers[a] == f2.peers[a] && f3.q[a] == f2.q[a]);
    assert(f3.q[b] == f2.q[b].push(rb.1.unwrap()));
    assert(f3.q[b].last() == rb.1.unwrap());
    assert(jinv(d, f3, a) && jinv(d, f3, b));
    assert(jneed(d, n, f3, a) && jneed(d, n, f3, b));
    assert forall|i: int| 0 <= i < 2 implies !(#[trigger] f3.peers[i]).needs_reset && quiet(d, n, f3.peers[i]) && jinv(d, f3, i) by {
        if i == a { } else { assert(i == b); }
    }
}
// a first connection between any two documents is a start, and so is a reconnect from any session state, whatever happened before
pub proof fn lemma_first_is_start(d: Deps, n: int, fw: FW)
    requires wf(d, n), s_init(fw, d, n), ensures start(d, n, fw),
{ lemma_sinit(d, n, fw); assert(fw.peers[0] == fresh(fw.peers[0], false)); assert(fw.peers[1] == fresh(fw.peers[1], false)); }
pub proof fn lemma_reconnect_is_start(d: Deps, n: int, fw: FW, k: nat)
    requires wf(d, n), sreach(d, n, fw, k), ensures start(d, n, sapply(d, n, fw, SStep::Reconnect)),
{
    lemma_sreach_sinv(d, n, fw, k);
    lemma_sstep(d, n, fw, SStep::Reconnect, sapply(d, n, fw, SStep::Reconnect));
}
// the theorem is not about an empty set of states: every start leads to a reachable state
pub proof fn lemma_start_reaches(d: Deps, n: int, fw: FW) -> (r: FW)
    requires wf(d, n), start(d, n, fw), ensures xreach(d, n, r, 0, 0), r.peers[0].doc == fw.peers[0].doc, r.peers[1].doc == fw.peers[1].doc,
{
    let ba = fw.peers[0].doc; let bb = fw.peers[1].doc;
    assert(ginit_ok(d, n, fw, ba, bb));
    assert(gi1(d, n, fw, ba).peers[1] == fw.peers[1]);
    ginit(d, n, fw, ba, bb)
}

// ---- the theorem
// one local edit (one or more changes), then generate
pub open spec fn estep(d: Deps, n: int, fw: FW, fw2: FW) -> bool {
    exists|who: int, cs: Seq<int>, bloom: ISet<int>| #[trigger] edok(d, n, fw, who, cs, bloom) && fw2 == ed(d, n, fw, who, cs, bloom)
}
// a delivery, or a local edit, which adds one to the number of edits
pub open spec fn xstep(d: Deps, n: int, f1: FW, e1: nat, fw: FW, e: nat) -> bool {
    (e1 == e && dstep(d, n, f1, fw)) || (e1 + 1 == e && estep(d, n, f1, fw))
}
// the first states: both peers have sent their first message, or one has (perhaps several, after
// edits) and the other has just answered them all at once
pub open spec fn first(d: Deps, n: int, fw: FW) -> bool {
    (exists|fw0: FW, ba: ISet<int>, bb: ISet<int>| start(d, n, fw0) && #[trigger] ginit_ok(d, n, fw0, ba, bb) && fw == ginit(d, n, fw0, ba, bb))
    || (exists|f0: FW, a: int, k0: nat, ss: Seq<ISet<int>>, bb: ISet<int>| #[trigger] solo(d, n, f0, a, k0) && #[trigger] lone_ok(d, n, f0, a, ss, bb) && fw == lone(d, n, f0, a, ss, bb))
}
// states reachable from a fresh connection by deliveries and at most e local edits
pub open spec fn xreach(d: Deps, n: int, fw: FW, e: nat, k: nat) -> bool decreases k {
    if k == 0 {
        first(d, n, fw)
    } else {
        exists|f1: FW, e1: nat| xreach(d, n, f1, e1, (k - 1) as nat) && #[trigger] xstep(d, n, f1, e1, fw, e)
    }
}
pub proof fn lemma_xreach(d: Deps, n: int, fw: FW, e: nat, k: nat)
    requires wf(d, n), xreach(d, n, fw, e, k), ensures vinv(d, n, fw), total(fw) <= 2 + e, decreases k,
{
    if k == 0 {
        if exists|f0: FW, a: int, k0: nat, ss: Seq<ISet<int>>, bb: ISet<int>| #[trigger] solo(d, n, f0, a, k0) && #[trigger] lone_ok(d, n, f0, a, ss, bb) && fw == lone(d, n, f0, a, ss, bb) {
            let (f0, a, k0, ss, bb) = choose|f0: FW, a: int, k0: nat, ss: Seq<ISet<int>>, bb: ISet<int>| #[trigger] solo(d, n, f0, a, k0) && #[trigger] lone_ok(d, n, f0, a, ss, bb) && fw == lone(d, n, f0, a, ss, bb);
            lemma_lone(d, n, f0, a, k0, ss, bb);
        } else {
            let (fw0, ba, bb) = choose|fw0: FW, ba: ISet<int>, bb: ISet<int>| start(d, n, fw0) && #[trigger] ginit_ok(d, n, fw0, ba, bb) && fw == ginit(d, n, fw0, ba, bb);
            lemma_start(d, n, fw0, ba, bb);
            let f1 = gi1(d, n, fw0, ba);
            lemma_cgen(d, n, fw0, 0, ba);
            lemma_cgen(d, n, f1, 1, bb);
            assert(f1.peers[1] == fw0.peers[1] && fw.peers[0] == f1.peers[0] && fw.q[0] == f1.q[0]);
            assert(jneed(d, n, fw, 0));
        }
    } else {
        reveal_with_fuel(xreach, 2);
        let (f1, e1) = choose|f1: FW, e1: nat| xreach(d, n, f1, e1, (k - 1) as nat) && #[trigger] xstep(d, n, f1, e1, fw, e);
        lemma_xreach(d, n, f1, e1, (k - 1) as nat);
        if e1 == e {
            lemma_dstep(d, n, f1, fw);
        } else {
            let (who, cs, bloom) = choose|who: int, cs: Seq<int>, bloom: ISet<int>| #[trigger] edok(d, n, f1, who, cs, bloom) && fw == ed(d, n, f1, who, cs, bloom);
            lemma_vedit(d, n, f1, who, cs, bloom);
        }
    }
}
// while a message is in flight, it can be delivered
proof fn lemma_can_step(d: Deps, n: int, fw: FW)
    requires wf(d, n), vinv(d, n, fw), total(fw) > 0, ensures exists|fw2: FW| dstep(d, n, fw, fw2),
{
    let y = if fw.q[0].len() > 0 { 0int } else { 1int }; let who = 1 - y;
    let w = abs_w(fw); let p = fw.peers[who]; let m = fw.q[y][0];
    assert(w.net[y] == qset(fw.q[y]));
    assert(fw.q[y].contains(m)); assert(w.net[y].contains(m));
    assert(xinv_p(d, n, w, y) && xinv_p(d, n, w, who) && peer_inv(d, n, w, who));
    let pool = p.queue.union(m.changes);
    let s2 = if m.changes == ISet::<int>::empty() { p.doc } else { drain_set(d, p.doc, pool) };
    lemma_drain_exists(d, n, p.doc, pool);
    if m.changes == ISet::<int>::empty() {
        assert(pool =~= p.queue);
        assert(drain_ok(d, p.doc, pool, p.doc));
    }
    let f1 = ms1(d, n, fw, who, s2);
    let bloom = f1.peers[who].doc.difference(closure(d, n, f1.peers[who].shared_heads));
    assert(msok(d, n, fw, who, s2, bloom));
    assert(dstep(d, n, fw, ms(d, n, fw, who, s2, bloom)));
}
// the most deliveries that can follow a state with t messages in flight and p = phi
pub open spec fn live_bound(t: nat, p: nat) -> int { (4 * (2 * t + 1) * (p + 1) + 2 * t) as int }
// THEOREM (samod as written, reliable in-order transport): take any state reached from a fresh connection with at most e
// local edits, and any run of deliveries from it with no further edit. The run has at most `live_bound` deliveries. At its
// last state, either a message is left and can be delivered, or no message is left and the documents are equal.
pub proof fn theorem_samod_plain_live(d: Deps, n: int, ws: Seq<FW>, e: nat, k: nat)
    requires wf(d, n), drun(d, n, ws), xreach(d, n, ws[0], e, k),
    ensures ws.len() - 1 <= live_bound(2 + e, phi(n, abs_w(ws[0]))),
        total(ws.last()) > 0 ==> exists|fw2: FW| dstep(d, n, ws.last(), fw2),
        total(ws.last()) == 0 ==> ws.last().peers[0].doc == ws.last().peers[1].doc,
{
    let t = 2 + e;
    lemma_xreach(d, n, ws[0], e, k);
    lemma_run_inv(d, n, ws, ws.len() - 1);
    if total(ws.last()) > 0 { lemma_can_step(d, n, ws.last()); } else { lemma_quiescent_equal(d, n, ws.last()); }
    lemma_run_short(d, n, ws, t);
}
pub open spec fn delivers_at(d: Deps, n: int, fws: spec_fn(nat) -> FW, i: nat) -> bool { dstep(d, n, fws(i), fws(i + 1)) }
// COROLLARY: there is no endless exchange: no infinite sequence of deliveries exists.
pub proof fn theorem_samod_no_endless_exchange(d: Deps, n: int, fws: spec_fn(nat) -> FW, e: nat, k: nat)
    requires wf(d, n), xreach(d, n, fws(0), e, k), ensures !(forall|i: nat| #[trigger] delivers_at(d, n, fws, i)),
{
    if forall|i: nat| #[trigger] delivers_at(d, n, fws, i) {
        let b = live_bound(2 + e, phi(n, abs_w(fws(0))));
        let len = if b < 0 { 2nat } else { (b + 2) as nat };
        let ws = Seq::new(len, |i: int| fws(i as nat));
        assert forall|i: int| 0 <= i < ws.len() - 1 implies #[trigger] dok(d, n, ws, i) by { assert(delivers_at(d, n, fws, i as nat)); assert(ws[i] == fws(i as nat) && ws[i + 1] == fws((i + 1) as nat)); }
        theorem_samod_plain_live(d, n, ws, e, k);
    }
}
proof fn lemma_run_inv(d: Deps, n: int, ws: Seq<FW>, i: int)
    requires wf(d, n), drun(d, n, ws), vinv(d, n, ws[0]), 0 <= i < ws.len(),
    ensures vinv(d, n, ws[i]), total(ws[i]) <= total(ws[0]), phi(n, abs_w(ws[i])) <= phi(n, abs_w(ws[0])), decreases i,
{
    if i > 0 { lemma_run_inv(d, n, ws, i - 1); assert(dok(d, n, ws, i - 1)); lemma_dstep(d, n, ws[i - 1], ws[i]); }
}
// phase 1: the first i states have different documents
proof fn lemma_phase1(d: Deps, n: int, ws: Seq<FW>, t: nat, i: int)
    requires wf(d, n), drun(d, n, ws), vinv(d, n, ws[0]), total(ws[0]) <= t, 0 < i <= ws.len(),
        forall|j: int| 0 <= j < i ==> !same(#[trigger] ws[j]),
    ensures i <= 4 * (2 * t + 1) * phi(n, abs_w(ws[0])) + 4 * (2 * t + 1),
{
    let u = ws.subrange(0, i);
    assert forall|j: int| 0 <= j < u.len() - 1 implies #[trigger] dok(d, n, u, j) by { assert(dok(d, n, ws, j)); assert(u[j] == ws[j] && u[j + 1] == ws[j + 1]); }
    assert forall|j: int| 0 <= j < u.len() implies !same(#[trigger] u[j]) by { assert(u[j] == ws[j]); }
    assert(u[0] == ws[0]); assert(!same(ws[0]));
    let a = behind(ws[0]);
    lemma_behind(ws[0]);
    lemma_trk_exists(d, n, ws[0], a);
    let (s, x) = choose|s: int, x: int| trk(d, ws[0], a, s, x);
    lemma_differ_short(d, n, u, t, s, x);
    lemma_mu_small(d, ws[0], a, s, x, t);
}
// phase 2: from state i on the documents are equal
proof fn lemma_phase2(d: Deps, n: int, ws: Seq<FW>, t: nat, i: int)
    requires wf(d, n), drun(d, n, ws), vinv(d, n, ws[0]), total(ws[0]) <= t, 0 <= i < ws.len(), same(ws[i]),
    ensures ws.len() - 1 - i <= 2 * t,
{
    let v = ws.subrange(i, ws.len() as int);
    lemma_run_inv(d, n, ws, i);
    assert forall|j: int| 0 <= j < v.len() - 1 implies #[trigger] dok(d, n, v, j) by { assert(dok(d, n, ws, i + j)); assert(v[j] == ws[i + j] && v[j + 1] == ws[i + j + 1]); }
    assert(v[0] == ws[i]);
    lemma_same_short(d, n, v);
    let h = heads(d, v[0].peers[0].doc);
    lemma_wt_le(v[0].q[0], h); lemma_wt_le(v[0].q[1], h);
}
proof fn lemma_run_short(d: Deps, n: int, ws: Seq<FW>, t: nat)
    requires wf(d, n), drun(d, n, ws), vinv(d, n, ws[0]), total(ws[0]) <= t,
    ensures ws.len() - 1 <= live_bound(t, phi(n, abs_w(ws[0]))),
{
    let c = 4 * (2 * t + 1); let p0 = phi(n, abs_w(ws[0]));
    let i = lemma_first_same(ws, 0);
    if i > 0 { lemma_phase1(d, n, ws, t, i); }
    if i < ws.len() { lemma_phase2(d, n, ws, t, i); }
    assert(c * p0 >= 0) by (nonlinear_arith) requires c >= 0, p0 >= 0;
    assert(c * (p0 + 1) == c * p0 + c) by (nonlinear_arith);
}
proof fn lemma_first_same(ws: Seq<FW>, from: int) -> (i: int)
    requires 0 <= from <= ws.len(), forall|j: int| 0 <= j < from ==> !same(#[trigger] ws[j]),
    ensures from <= i <= ws.len(), forall|j: int| 0 <= j < i ==> !same(#[trigger] ws[j]), i < ws.len() ==> same(ws[i]),
    decreases ws.len() - from,
{
    if from == ws.len() || same(ws[from]) { from } else { lemma_first_same(ws, from + 1) }
}
} // verus!
} // mod plain_live
// =====================================================================================
// Part 19: samod WITH the optional timeout reaches agreement although the two timers are independent and messages get lost.
//
// A run is any endless sequence of steps of the two computers: a timer fires, a message is made, received or thrown away.
// The steps of the two sides may be mixed in any way. There are no rounds and no quiet periods. Excluded are only new edits and
// restarts of the sync state (`allowed`): the run starts after the last of these, in any state that the session can be in.
//
// Assumptions, for each of the two computers:
//   `timer_keeps_firing`  its timer fires again and again, and it then makes a message at once if it has something to say (so
//                         a side that is set to stay silent until it has heard something counts from then on). Nothing is said about how often, or about the other timer;
//   `link_fair`           if its timer makes it send endlessly many messages, then endlessly many of THESE are received.
//                         All other messages may be lost.
// Theorem: the two documents become equal and stay equal. `theorem_assumptions_can_be_met` builds a run that meets the assumptions,
// with one timer twice as fast as the other, and with every second timer message of one side lost.
//
// Why. Suppose the documents stay different; then from some point m on nothing changes in them (`phi` stops falling), and some
// change of b never gets to a.
// (1) Each timer message of b states b's newest changes. One is received. From then on a knows them, because all later messages say
//     the same, and messages arrive in order (`lemma_heard`).
// (2) So from then on each timer message of a asks for one certain change x that a lacks. One is received. From then on b knows
//     that a wants x.
// (3) So from then on each timer message of b carries x: the timer made b forget that it had sent x. One is received. Then a has x,
//     which contradicts the assumption.
// =====================================================================================
pub mod own_timers {
use super::*;
verus! {
pub struct Run { pub f: spec_fn(nat) -> FW, pub s: spec_fn(nat) -> SStep }
pub open spec fn allowed(st: SStep) -> bool { !(st is Edit) && !(st is Fresh) && !(st is Reconnect) }
pub open spec fn rstep(d: Deps, n: int, r: Run, k: nat) -> bool { snext(d, n, (r.f)(k), (r.s)(k), (r.f)(k + 1)) && allowed((r.s)(k)) }
pub open spec fn is_run(d: Deps, n: int, r: Run) -> bool { forall|k: nat| #[trigger] rstep(d, n, r, k) }

// ---- which messages are timer messages, and which are received
pub open spec fn gen_by(st: SStep, i: int) -> bool { match st { SStep::Gen { who, .. } => who == i, _ => false } }
pub open spec fn recv_by(st: SStep, i: int) -> bool { match st { SStep::Recv { who, .. } => who == i, _ => false } }
pub open spec fn drop_by(st: SStep, i: int) -> bool { match st { SStep::DropRecv { who, .. } => who == i, _ => false } }
// i makes a message in step k
pub open spec fn sent(r: Run, k: nat, i: int) -> bool { gen_by((r.s)(k), i) && (r.f)(k + 1).q[i].len() > (r.f)(k).q[i].len() }
pub open spec fn out(r: Run, k: nat, i: int) -> Msg { (r.f)(k + 1).q[i].last() }
// for each message on its way: the number of the step that made it (-1: it was on its way at the start)
pub open spec fn tags(r: Run, k: nat) -> Seq<Seq<int>> decreases k {
    if k == 0 { Seq::new(2, |i: int| Seq::new((r.f)(0).q[i].len(), |j: int| -1)) } else {
        let k1 = (k - 1) as nat; let t = tags(r, k1);
        match (r.s)(k1) {
            SStep::Gen { who, .. } => if sent(r, k1, who) { t.update(who, t[who].push(k1 as int)) } else { t },
            SStep::Recv { who, .. } => t.update(1 - who, t[1 - who].subrange(1, t[1 - who].len() as int)),
            SStep::DropRecv { who, .. } => t.update(1 - who, t[1 - who].subrange(1, t[1 - who].len() as int)),
            _ => t,
        }
    }
}
// the other side receives, in step j, the message that i made in step t
pub open spec fn got(r: Run, j: nat, i: int, t: int) -> bool { recv_by((r.s)(j), 1 - i) && tags(r, j)[i][0] == t }
// i's timer fires in step k (the code answers it with a generate at once)
pub open spec fn fires(r: Run, k: nat, i: int) -> bool { (r.s)(k) == (SStep::Timeout { who: i }) && gen_by((r.s)(k + 1), i) }
pub open spec fn timer_msg(r: Run, k: nat, i: int) -> bool { fires(r, k, i) && sent(r, k + 1, i) }
pub open spec fn timer_msg_got(r: Run, k: nat, j: nat, i: int) -> bool { timer_msg(r, k, i) && got(r, j, i, k as int + 1) }

pub open spec fn fires_after(r: Run, i: int, m: nat) -> bool { exists|k: nat| k >= m && #[trigger] fires(r, k, i) }
pub open spec fn timer_keeps_firing(r: Run, i: int) -> bool { forall|m: nat| #[trigger] fires_after(r, i, m) }
pub open spec fn sends_after(r: Run, i: int, m: nat) -> bool { exists|k: nat| k >= m && #[trigger] timer_msg(r, k, i) }
pub open spec fn gets_after(r: Run, i: int, m: nat) -> bool { exists|k: nat, j: nat| k >= m && #[trigger] timer_msg_got(r, k, j, i) }
pub open spec fn link_fair(r: Run, i: int) -> bool { (forall|m: nat| #[trigger] sends_after(r, i, m)) ==> (forall|m: nat| #[trigger] gets_after(r, i, m)) }

// ---- invariants along a run
proof fn lemma_inv(d: Deps, n: int, r: Run, k: nat)
    requires wf(d, n), is_run(d, n, r), sinv(d, n, abs_w((r.f)(0))),
    ensures sinv(d, n, abs_w((r.f)(k))), (r.f)(k).peers.len() == 2, (r.f)(k).q.len() == 2,
    decreases k,
{
    if k > 0 {
        let k1 = (k - 1) as nat;
        lemma_inv(d, n, r, k1); assert(rstep(d, n, r, k1));
        lemma_sstep(d, n, (r.f)(k1), (r.s)(k1), (r.f)(k));
    }
    let w = abs_w((r.f)(k));
    assert(w.peers.len() == 2 && w.net.len() == 2);
}
proof fn lemma_rel(d: Deps, n: int, r: Run, i: nat, j: nat)
    requires wf(d, n), is_run(d, n, r), sinv(d, n, abs_w((r.f)(0))), i <= j,
    ensures rel(abs_w((r.f)(i)), abs_w((r.f)(j))), phi(n, abs_w((r.f)(j))) <= phi(n, abs_w((r.f)(i))),
    decreases j - i,
{
    lemma_inv(d, n, r, i); lemma_inv(d, n, r, j);
    if i < j {
        let p = (j - 1) as nat;
        lemma_rel(d, n, r, i, p); lemma_inv(d, n, r, p); assert(rstep(d, n, r, p));
        lemma_sstep(d, n, (r.f)(p), (r.s)(p), (r.f)(j));
        lemma_rel_trans(abs_w((r.f)(i)), abs_w((r.f)(p)), abs_w((r.f)(j)));
    } else { lemma_rel_refl(abs_w((r.f)(i))); }
    lemma_phi_le(n, abs_w((r.f)(i)), abs_w((r.f)(j)));
}
// a tag names the message that was made in that step; tags are in order
pub open spec fn tag_ok(r: Run, k: nat, i: int) -> bool {
    let t = tags(r, k)[i];
    t.len() == (r.f)(k).q[i].len()
    && (forall|p: int| 0 <= p < t.len() ==> -1 <= #[trigger] t[p] < k && (t[p] >= 0 ==> sent(r, t[p] as nat, i) && (r.f)(k).q[i][p] == out(r, t[p] as nat, i)))
    && (forall|p: int, q: int| 0 <= p < q < t.len() ==> #[trigger] t[p] <= #[trigger] t[q])
}
proof fn lemma_tags(d: Deps, n: int, r: Run, k: nat)
    requires wf(d, n), is_run(d, n, r), sinv(d, n, abs_w((r.f)(0))),
    ensures tags(r, k).len() == 2, tag_ok(r, k, 0), tag_ok(r, k, 1),
    decreases k,
{
    lemma_inv(d, n, r, k);
    if k > 0 {
        let k1 = (k - 1) as nat;
        lemma_tags(d, n, r, k1); lemma_inv(d, n, r, k1); assert(rstep(d, n, r, k1));
        let f = (r.f)(k1); let f2 = (r.f)(k); let t = tags(r, k1); let t2 = tags(r, k);
        assert forall|i: int| 0 <= i < 2 implies #[trigger] tag_ok(r, k, i) by {
            assert(tag_ok(r, k1, i));
            match (r.s)(k1) {
                SStep::Gen { who, bloom, fake } => {
                    if i == who && sent(r, k1, who) {
                        let m = gen(d, n, f.peers[who], bloom, fake).1.unwrap();
                        assert(f2.q[i] == f.q[i].push(m));
                        assert(t2[i] == t[i].push(k1 as int));
                        assert(out(r, k1, i) == m);
                    } else { assert(f2.q[i] == f.q[i]); assert(t2[i] == t[i]); }
                }
                SStep::Recv { who, .. } => {
                    if i == 1 - who {
                        assert(f2.q[i] == f.q[i].subrange(1, f.q[i].len() as int));
                        assert(t2[i] == t[i].subrange(1, t[i].len() as int));
                        assert forall|p: int| 0 <= p < t2[i].len() implies #[trigger] t2[i][p] == t[i][p + 1] && f2.q[i][p] == f.q[i][p + 1] by {}
                    } else { assert(f2.q[i] == f.q[i]); assert(t2[i] == t[i]); }
                }
                SStep::DropRecv { who, .. } => {
                    if i == 1 - who {
                        assert(f2.q[i] == f.q[i].subrange(1, f.q[i].len() as int));
                        assert(t2[i] == t[i].subrange(1, t[i].len() as int));
                        assert forall|p: int| 0 <= p < t2[i].len() implies #[trigger] t2[i][p] == t[i][p + 1] && f2.q[i][p] == f.q[i][p + 1] by {}
                    } else { assert(f2.q[i] == f.q[i]); assert(t2[i] == t[i]); }
                }
                _ => { assert(f2.q == f.q); assert(t2 == t); }
            }
        }
    }
}

// ---- knowledge: what the other side has heard from i
pub open spec fn heard(p: Peer, good: spec_fn(Msg) -> bool) -> bool {
    exists|m: Msg| #[trigger] good(m) && p.their_heads == Some(m.heads) && p.their_need == Some(m.need) && p.their_have == Some(m.have)
}
pub open spec fn all_good(r: Run, i: int, s: nat, good: spec_fn(Msg) -> bool) -> bool { forall|t: nat| t >= s && #[trigger] sent(r, t, i) ==> good(out(r, t, i)) }
pub open spec fn tags_ge(r: Run, k: nat, i: int, s: nat) -> bool { forall|p: int| 0 <= p < tags(r, k)[i].len() ==> #[trigger] tags(r, k)[i][p] >= s }
// If every message that i makes from step s on is good, and one of them has been received, then the other side knows a good message
// from then on: messages arrive in order, so it never hears older news again.
proof fn lemma_heard(d: Deps, n: int, r: Run, i: int, s: nat, good: spec_fn(Msg) -> bool, j: nat, t: nat, k: nat)
    requires wf(d, n), is_run(d, n, r), sinv(d, n, abs_w((r.f)(0))), 0 <= i < 2, all_good(r, i, s, good), got(r, j, i, t as int), t >= s, k > j,
    ensures heard((r.f)(k).peers[1 - i], good), tags_ge(r, k, i, s), t < j,
    decreases k,
{
    let o = 1 - i; let k1 = (k - 1) as nat;
    lemma_tags(d, n, r, k1); lemma_inv(d, n, r, k1); assert(rstep(d, n, r, k1)); assert(tag_ok(r, k1, i));
    let f = (r.f)(k1); let f2 = (r.f)(k); let tt = tags(r, k1); let t2 = tags(r, k);
    assert(f2.peers.len() == 2);
    if k1 > j { lemma_heard(d, n, r, i, s, good, j, t, k1); }
    if recv_by((r.s)(k1), o) {
        assert(tt[i].len() > 0);
        assert(tt[i][0] >= s);
        assert(good(f.q[i][0]));
        assert(f2.peers[o].their_heads == Some(f.q[i][0].heads));
        assert(t2[i] == tt[i].subrange(1, tt[i].len() as int));
        assert forall|p: int| 0 <= p < t2[i].len() implies #[trigger] t2[i][p] >= s by { assert(t2[i][p] == tt[i][p + 1]); assert(tt[i][0] <= tt[i][p + 1]); }
    } else {
        assert(k1 > j);
        let m = choose|m: Msg| #[trigger] good(m) && f.peers[o].their_heads == Some(m.heads) && f.peers[o].their_need == Some(m.need) && f.peers[o].their_have == Some(m.have);
        assert(f2.peers[o].their_heads == f.peers[o].their_heads && f2.peers[o].their_need == f.peers[o].their_need && f2.peers[o].their_have == f.peers[o].their_have);
        assert(good(m));
        assert forall|p: int| 0 <= p < t2[i].len() implies #[trigger] t2[i][p] >= s by {
            if gen_by((r.s)(k1), i) && sent(r, k1, i) { assert(t2[i] == tt[i].push(k1 as int)); if p < tt[i].len() { assert(t2[i][p] == tt[i][p]); } }
            else if drop_by((r.s)(k1), o) { assert(t2[i] == tt[i].subrange(1, tt[i].len() as int)); assert(t2[i][p] == tt[i][p + 1]); }
            else { assert(t2[i] == tt[i]); }
        }
    }
}

// ---- what a message says
proof fn lemma_msg(d: Deps, n: int, r: Run, k: nat, i: int)
    requires wf(d, n), is_run(d, n, r), sinv(d, n, abs_w((r.f)(0))), 0 <= i < 2, sent(r, k, i),
    ensures ({ let p = (r.f)(k).peers[i]; let m = out(r, k, i);
        &&& m.need == missing(d, n, p.doc, p.queue, opt_set(p.their_heads))
        &&& send_set(d, n, p).subset_of(m.changes)
        &&& !p.needs_reset ==> m.heads == heads(d, p.doc) }),
{
    lemma_inv(d, n, r, k); assert(rstep(d, n, r, k));
    let f = (r.f)(k); let p = f.peers[i];
    assert(abs_w(f).peers[i] == p);
    lemma_no_reset(d, n, abs_w(f), i);
    match (r.s)(k) {
        SStep::Gen { who, bloom, fake } => {
            lemma_sends(d, n, p, bloom);
            let g = gen(d, n, p, bloom, fake);
            assert(g.1 is Some);
            assert((r.f)(k + 1).q[i] == f.q[i].push(g.1.unwrap()));
        }
        _ => {}
    }
}
// if i does not know that the other side has the same newest changes, its timer makes it send; afterwards no reset is pending
proof fn lemma_fire(d: Deps, n: int, r: Run, k: nat, i: int)
    requires wf(d, n), is_run(d, n, r), sinv(d, n, abs_w((r.f)(0))), 0 <= i < 2, fires(r, k, i),
        (r.f)(k).peers[i].their_heads != Some(heads(d, (r.f)(k).peers[i].doc)),
    ensures timer_msg(r, k, i), (r.f)(k + 1).peers[i] == tmo((r.f)(k).peers[i]), !(r.f)(k + 2).peers[i].needs_reset,
{
    lemma_inv(d, n, r, k); lemma_inv(d, n, r, k + 1); assert(rstep(d, n, r, k)); assert(rstep(d, n, r, k + 1));
    let f1 = (r.f)(k + 1); let p1 = f1.peers[i];
    assert(p1 == tmo((r.f)(k).peers[i]));
    assert(abs_w(f1).peers[i] == p1);
    lemma_no_reset(d, n, abs_w(f1), i);
    match (r.s)(k + 1) {
        SStep::Gen { who, bloom, fake } => {
            lemma_gen_ns(d, n, p1, bloom, fake);
            let g = gen(d, n, p1, bloom, fake);
            assert((r.f)(k + 2) == sapply(d, n, f1, (r.s)(k + 1)));
            assert((r.f)(k + 2).q[i] == f1.q[i].push(g.1.unwrap()));
            assert((r.f)(k + 2).peers[i] == g.0);
            assert(((k + 1) as nat) + 1 == k + 2);
        }
        _ => {}
    }
}
proof fn lemma_no_pending_reset(d: Deps, n: int, r: Run, i: int, s: nat, k: nat)
    requires wf(d, n), is_run(d, n, r), sinv(d, n, abs_w((r.f)(0))), 0 <= i < 2, s <= k, !(r.f)(s).peers[i].needs_reset,
    ensures !(r.f)(k).peers[i].needs_reset, decreases k,
{
    if k > s { let k1 = (k - 1) as nat; lemma_no_pending_reset(d, n, r, i, s, k1); lemma_inv(d, n, r, k1); assert(rstep(d, n, r, k1)); }
}

// ---- progress: while the documents differ, something that was missing arrives
pub open spec fn differ(fw: FW) -> bool { fw.peers[0].doc != fw.peers[1].doc }
// from step m on, documents and queues do not change any more
pub open spec fn frozen(n: int, r: Run, m: nat) -> bool { forall|k: nat| k >= m ==> phi(n, #[trigger] abs_w((r.f)(k))) == phi(n, abs_w((r.f)(m))) }
proof fn lemma_frozen(d: Deps, n: int, r: Run, m: nat, k: nat)
    requires wf(d, n), is_run(d, n, r), sinv(d, n, abs_w((r.f)(0))), frozen(n, r, m), k >= m,
    ensures forall|i: int| 0 <= i < 2 ==> (#[trigger] (r.f)(k).peers[i]).doc == (r.f)(m).peers[i].doc && (r.f)(k).peers[i].queue == (r.f)(m).peers[i].queue,
{
    lemma_inv(d, n, r, m); lemma_inv(d, n, r, k); lemma_rel(d, n, r, m, k);
    let w = abs_w((r.f)(m)); let w2 = abs_w((r.f)(k));
    lemma_const(d, n, w, w2);
    assert forall|i: int| 0 <= i < 2 implies (#[trigger] (r.f)(k).peers[i]).doc == (r.f)(m).peers[i].doc && (r.f)(k).peers[i].queue == (r.f)(m).peers[i].queue by {
        assert(w2.peers[i] == (r.f)(k).peers[i] && w.peers[i] == (r.f)(m).peers[i]);
    }
}
pub open spec fn hyp(d: Deps, n: int, r: Run) -> bool {
    wf(d, n) && is_run(d, n, r) && sinv(d, n, abs_w((r.f)(0)))
    && timer_keeps_firing(r, 0) && timer_keeps_firing(r, 1) && link_fair(r, 0) && link_fair(r, 1)
}
// if i never learns that both are equal, then some timer message that it makes after step m is received
proof fn lemma_gets(d: Deps, n: int, r: Run, i: int, s: nat, m: nat) -> (kj: (nat, nat))
    requires hyp(d, n, r), 0 <= i < 2,
        forall|k: nat| k >= s ==> (#[trigger] (r.f)(k)).peers[i].their_heads != Some(heads(d, (r.f)(k).peers[i].doc)),
    ensures kj.0 >= m, timer_msg_got(r, kj.0, kj.1, i),
{
    assert forall|m2: nat| #[trigger] sends_after(r, i, m2) by {
        let m3 = if m2 >= s { m2 } else { s };
        assert(timer_keeps_firing(r, i)); assert(fires_after(r, i, m3));
        let k = choose|k: nat| k >= m3 && #[trigger] fires(r, k, i);
        lemma_fire(d, n, r, k, i);
        assert(timer_msg(r, k, i));
    }
    assert(link_fair(r, i)); assert(gets_after(r, i, m));
    choose|k: nat, j: nat| k >= m && #[trigger] timer_msg_got(r, k, j, i)
}
proof fn lemma_not_frozen(d: Deps, n: int, r: Run, m: nat, a: int)
    requires hyp(d, n, r), frozen(n, r, m), 0 <= a < 2, !(r.f)(m).peers[1 - a].doc.subset_of((r.f)(m).peers[a].doc),
    ensures false,
{
    let b = 1 - a;
    let da = (r.f)(m).peers[a].doc; let qa = (r.f)(m).peers[a].queue; let db = (r.f)(m).peers[b].doc; let hb = heads(d, db);
    lemma_inv(d, n, r, m);
    let w = abs_w((r.f)(m));
    assert(w.peers[a] == (r.f)(m).peers[a] && w.peers[b] == (r.f)(m).peers[b]);
    assert(peer_inv(d, n, w, a) && peer_inv(d, n, w, b) && xinv_p(d, n, w, a));
    lemma_heads_ne(d, n, da, db);
    lemma_exists_missing(d, n, da, qa, db);
    let x = choose|x: int| missing(d, n, da, qa, hb).contains(x) && db.contains(x) && !da.contains(x) && !qa.contains(x);
    // b cannot believe that a has its newest changes
    assert forall|k: nat| k >= m implies (#[trigger] (r.f)(k)).peers[b].their_heads != Some(heads(d, (r.f)(k).peers[b].doc)) by {
        lemma_inv(d, n, r, k); lemma_frozen(d, n, r, m, k);
        let wk = abs_w((r.f)(k));
        assert(wk.peers[a] == (r.f)(k).peers[a] && wk.peers[b] == (r.f)(k).peers[b]);
        lemma_not_known(d, n, wk, a);
    }
    // (1) a hears b's newest changes
    assert(timer_keeps_firing(r, b)); assert(fires_after(r, b, m));
    let k0 = choose|k: nat| k >= m && #[trigger] fires(r, k, b);
    lemma_fire(d, n, r, k0, b);
    let s1 = k0 + 2;
    let good1 = |mm: Msg| mm.heads == hb;
    assert forall|t: nat| t >= s1 && #[trigger] sent(r, t, b) implies good1(out(r, t, b)) by {
        lemma_msg(d, n, r, t, b); lemma_frozen(d, n, r, m, t); lemma_no_pending_reset(d, n, r, b, s1, t);
    }
    let (k1, j1) = lemma_gets(d, n, r, b, m, s1);
    assert forall|k: nat| k >= j1 + 1 implies (#[trigger] (r.f)(k)).peers[a].their_heads == Some(hb) by {
        lemma_heard(d, n, r, b, s1, good1, j1, k1 + 1, k);
    }
    lemma_heard(d, n, r, b, s1, good1, j1, k1 + 1, j1 + 1);
    // (2) b hears that a wants x
    let s2 = j1 + 1;
    assert(s2 >= m);
    let good2 = |mm: Msg| mm.need.contains(x);
    assert forall|t: nat| t >= s2 && #[trigger] sent(r, t, a) implies good2(out(r, t, a)) by {
        lemma_msg(d, n, r, t, a); lemma_frozen(d, n, r, m, t);
        assert((r.f)(t).peers[a].their_heads == Some(hb));
    }
    assert forall|k: nat| k >= s2 implies (#[trigger] (r.f)(k)).peers[a].their_heads != Some(heads(d, (r.f)(k).peers[a].doc)) by { lemma_frozen(d, n, r, m, k); }
    let (k2, j2) = lemma_gets(d, n, r, a, s2, s2);
    lemma_heard(d, n, r, a, s2, good2, j2, k2 + 1, j2 + 1);
    // (3) a gets x
    let (k3, j3) = lemma_gets(d, n, r, b, m, j2 + 1);
    lemma_heard(d, n, r, a, s2, good2, j2, k2 + 1, k3);
    lemma_inv(d, n, r, k3); lemma_frozen(d, n, r, m, k3); assert(rstep(d, n, r, k3));
    let pb = (r.f)(k3).peers[b]; let pb1 = (r.f)(k3 + 1).peers[b];
    assert(pb1 == tmo(pb));
    let mm = choose|mm: Msg| #[trigger] good2(mm) && pb.their_heads == Some(mm.heads) && pb.their_need == Some(mm.need) && pb.their_have == Some(mm.have);
    lemma_send_has_need(d, n, db, mm.have, mm.need, x);
    assert(send_set(d, n, pb1).contains(x));
    lemma_msg(d, n, r, k3 + 1, b);
    let mx = out(r, k3 + 1, b);
    assert(mx.changes.contains(x));
    lemma_tags(d, n, r, j3); assert(tag_ok(r, j3, b)); lemma_inv(d, n, r, j3); assert(rstep(d, n, r, j3));
    assert(tags(r, j3)[b][0] == k3 + 1);
    assert((r.f)(j3).q[b][0] == mx);
    assert(j3 >= m);
    lemma_frozen(d, n, r, m, j3 + 1);
    let pa2 = (r.f)(j3 + 1).peers[a];
    assert(pa2.doc.contains(x) || pa2.queue.contains(x));
}
proof fn lemma_agree(d: Deps, n: int, r: Run, v: nat, m: nat) -> (k: nat)
    requires hyp(d, n, r), phi(n, abs_w((r.f)(m))) <= v, ensures k >= m, !differ((r.f)(k)), decreases v,
{
    if !differ((r.f)(m)) { return m; }
    lemma_inv(d, n, r, m);
    if frozen(n, r, m) {
        let p0 = (r.f)(m).peers[0].doc; let p1 = (r.f)(m).peers[1].doc;
        if p1.subset_of(p0) { if p0.subset_of(p1) { assert(p0 =~= p1); } lemma_not_frozen(d, n, r, m, 1); } else { lemma_not_frozen(d, n, r, m, 0); }
        m
    } else {
        let k = choose|k: nat| k >= m && phi(n, #[trigger] abs_w((r.f)(k))) != phi(n, abs_w((r.f)(m)));
        lemma_rel(d, n, r, m, k);
        lemma_agree(d, n, r, (v - 1) as nat, k)
    }
}
// THEOREM. The run starts in any state that a session can reach (`sreach`: after any edits, losses, restarts and reconnects). Both
// timers keep firing, each at its own pace, and the timer messages of each side keep getting through (`link_fair`). Then from some step on the documents
// are equal.
pub proof fn theorem_samod_own_timers_live(d: Deps, n: int, r: Run, k0: nat)
    requires wf(d, n), sreach(d, n, (r.f)(0), k0), is_run(d, n, r),
        timer_keeps_firing(r, 0), timer_keeps_firing(r, 1), link_fair(r, 0), link_fair(r, 1),
    ensures exists|m: nat| agree_from(r, m),
{
    lemma_sreach_sinv(d, n, (r.f)(0), k0);
    let m = lemma_agree(d, n, r, phi(n, abs_w((r.f)(0))), 0);
    assert forall|k: nat| k >= m implies !differ(#[trigger] (r.f)(k)) by {
        lemma_rel(d, n, r, m, k); lemma_inv(d, n, r, m); lemma_inv(d, n, r, k);
        let w = abs_w((r.f)(m)); let w2 = abs_w((r.f)(k));
        assert(rel_i(w, w2, 0) && rel_i(w, w2, 1));
        assert(w2.peers[0].doc =~= w2.peers[1].doc);
        assert(w2.peers[0] == (r.f)(k).peers[0] && w2.peers[1] == (r.f)(k).peers[1]);
    }
    assert(agree_from(r, m));
}
pub open spec fn agree_from(r: Run, m: nat) -> bool { forall|k: nat| k >= m ==> !differ(#[trigger] (r.f)(k)) }

// ---- the assumptions can be met: a run in which A's timer fires twice as often as B's, and every second one of A's timer
// messages is lost. One turn has 9 steps: A's timer, A sends, B receives; A's timer, A sends, LOST; B's timer, B sends, A receives.
// If there is no message to receive or lose, a timer event without a generate stands in; it does not count as firing.
pub open spec fn pool(fw: FW, who: int) -> ISet<int> { fw.peers[who].queue.union(fw.q[1 - who][0].changes) }
pub open spec fn take(d: Deps, fw: FW, who: int) -> SStep {
    let p = fw.peers[who];
    SStep::Recv { who, s2: if fw.q[1 - who][0].changes == ISet::<int>::empty() { p.doc } else { drain_set(d, p.doc, pool(fw, who)) } }
}
pub open spec fn dst(d: Deps, k: nat, fw: FW) -> SStep {
    let c = k % 9;
    if c == 0 || c == 3 { SStep::Timeout { who: 0 } }
    else if c == 1 || c == 4 { SStep::Gen { who: 0, bloom: fw.peers[0].doc, fake: false } }
    else if c == 2 { if fw.q[0].len() > 0 { take(d, fw, 1) } else { SStep::Timeout { who: 0 } } }
    else if c == 5 { if fw.q[0].len() > 0 { SStep::DropRecv { who: 1, touch: false, clear: false } } else { SStep::Timeout { who: 0 } } }
    else if c == 6 { SStep::Timeout { who: 1 } }
    else if c == 7 { SStep::Gen { who: 1, bloom: fw.peers[1].doc, fake: false } }
    else { if fw.q[1].len() > 0 { take(d, fw, 0) } else { SStep::Timeout { who: 1 } } }
}
pub open spec fn dfw(d: Deps, n: int, fw0: FW, k: nat) -> FW decreases k {
    if k == 0 { fw0 } else { let f = dfw(d, n, fw0, (k - 1) as nat); sapply(d, n, f, dst(d, (k - 1) as nat, f)) }
}
pub open spec fn demo(d: Deps, n: int, fw0: FW) -> Run { Run { f: |k: nat| dfw(d, n, fw0, k), s: |k: nat| dst(d, k, dfw(d, n, fw0, k)) } }
pub open spec fn empty_net(fw: FW) -> bool { fw.q[0].len() == 0 && fw.q[1].len() == 0 }
pub open spec fn lens(c: nat, fw: FW) -> bool {
    (c == 2 || c == 5 || fw.q[0].len() == 0) && (c == 8 || fw.q[1].len() == 0) && fw.q[0].len() <= 1 && fw.q[1].len() <= 1
}
proof fn lemma_take(d: Deps, n: int, fw: FW, who: int)
    requires wf(d, n), sinv(d, n, abs_w(fw)), who == 0 || who == 1, fw.q[1 - who].len() > 0, ensures sguard(d, n, fw, take(d, fw, who)),
{
    let y = 1 - who; let w = abs_w(fw); let p = fw.peers[who]; let m = fw.q[y][0];
    assert(w.peers.len() == 2 && w.net.len() == 2);
    assert(w.net[y] == qset(fw.q[y]));
    assert(fw.q[y].contains(m)); assert(w.net[y].contains(m));
    assert(xinv_p(d, n, w, y) && xinv_p(d, n, w, who) && peer_inv(d, n, w, who));
    lemma_drain_exists(d, n, p.doc, pool(fw, who));
    if m.changes == ISet::<int>::empty() { assert(pool(fw, who) =~= p.queue); assert(drain_ok(d, p.doc, pool(fw, who), p.doc)); }
}
proof fn lemma_demo(d: Deps, n: int, fw0: FW, k: nat)
    requires wf(d, n), sinv(d, n, abs_w(fw0)), empty_net(fw0),
    ensures ({ let f = dfw(d, n, fw0, k); sinv(d, n, abs_w(f)) && f.peers.len() == 2 && f.q.len() == 2 && lens(k % 9, f)
        && rstep(d, n, demo(d, n, fw0), k) }),
    decreases k,
{
    let r = demo(d, n, fw0); let f = dfw(d, n, fw0, k);
    if k > 0 {
        let k1 = (k - 1) as nat; let f1 = dfw(d, n, fw0, k1);
        lemma_demo(d, n, fw0, k1);
        assert(rstep(d, n, r, k1));
        assert((r.f)(k1) == f1 && (r.f)(k1 + 1) == f);
        lemma_sstep(d, n, f1, (r.s)(k1), f);
        assert(k % 9 == (if k1 % 9 == 8 { 0 } else { k1 % 9 + 1 }));
    }
    assert(abs_w(f).peers.len() == 2 && abs_w(f).net.len() == 2);
    if f.q[0].len() > 0 { lemma_take(d, n, f, 1); }
    if f.q[1].len() > 0 { lemma_take(d, n, f, 0); }
    assert((r.f)(k + 1) == sapply(d, n, f, dst(d, k, f))) by { assert(((k + 1) - 1) as nat == k); }
    assert(sguard(d, n, f, dst(d, k, f)));
}
// a message made in step k + 1 with k % 9 == 0 or 6 is received in step k + 2
proof fn lemma_demo_got(d: Deps, n: int, fw0: FW, k: nat, i: int)
    requires wf(d, n), sinv(d, n, abs_w(fw0)), empty_net(fw0), timer_msg(demo(d, n, fw0), k, i), (k % 9 == 0 && i == 0) || (k % 9 == 6 && i == 1),
    ensures timer_msg_got(demo(d, n, fw0), k, k + 2, i),
{
    let r = demo(d, n, fw0);
    assert forall|j: nat| #[trigger] rstep(d, n, r, j) by { lemma_demo(d, n, fw0, j); }
    lemma_demo(d, n, fw0, k + 1); lemma_demo(d, n, fw0, k + 2);
    assert((k + 1) % 9 == k % 9 + 1 && (k + 2) % 9 == k % 9 + 2);
    lemma_tags(d, n, r, k + 1); assert(tag_ok(r, k + 1, i));
    assert((r.f)(k + 1).q[i].len() == 0);
    assert((r.f)((k + 1) as nat + 1) == (r.f)(k + 2));
    assert((r.f)(k + 2).q[i].len() > 0);
    assert(tags(r, k + 2)[i] == tags(r, k + 1)[i].push(k as int + 1));
}
// if A's second timer event in a turn makes it send, then so did the first: nothing in between could make A want to speak
proof fn lemma_demo_first(d: Deps, n: int, fw0: FW, k: nat)
    requires wf(d, n), sinv(d, n, abs_w(fw0)), empty_net(fw0), k % 9 == 0, timer_msg(demo(d, n, fw0), k + 3, 0),
    ensures timer_msg(demo(d, n, fw0), k, 0),
{
    let r = demo(d, n, fw0);
    lemma_demo(d, n, fw0, k); lemma_demo(d, n, fw0, k + 1); lemma_demo(d, n, fw0, k + 2); lemma_demo(d, n, fw0, k + 3); lemma_demo(d, n, fw0, k + 4);
    assert((k + 1) % 9 == 1 && (k + 2) % 9 == 2 && (k + 3) % 9 == 3 && (k + 4) % 9 == 4);
    assert(rstep(d, n, r, k) && rstep(d, n, r, k + 1) && rstep(d, n, r, k + 2) && rstep(d, n, r, k + 3) && rstep(d, n, r, k + 4));
    let f = (r.f)(k); let f1 = (r.f)(k + 1); let f2 = (r.f)(k + 2); let f3 = (r.f)(k + 3); let f4 = (r.f)(k + 4); let f5 = (r.f)(k + 5);
    assert(f1 == sapply(d, n, f, (r.s)(k)) && f2 == sapply(d, n, f1, (r.s)(k + 1)) && f3 == sapply(d, n, f2, (r.s)(k + 2)) && f4 == sapply(d, n, f3, (r.s)(k + 3)) && f5 == sapply(d, n, f4, (r.s)(k + 4)));
    let p = f1.peers[0];
    assert(p.sent_hashes == ISet::<int>::empty() && !p.in_flight);
    assert(fires(r, k, 0));
    if !sent(r, k + 1, 0) {
        let g = gen(d, n, p, p.doc, false);
        assert(g.1 is None); assert(g.0 == p);
        assert(f2.peers[0] == p); assert(f2.q[0].len() == 0);
        assert(tmo(p) == p);
        assert(f3.peers[0] == p); assert(f4.peers[0] == p);
        assert(f5.q[0] == f4.q[0]);
        assert(!sent(r, k + 4, 0));
        assert(false);
    }
}
proof fn lemma_demo_fires(d: Deps, n: int, fw0: FW, t: nat)
    ensures fires(demo(d, n, fw0), 9 * t, 0), fires(demo(d, n, fw0), 9 * t + 3, 0), fires(demo(d, n, fw0), 9 * t + 6, 1),
{
    assert((9 * t) % 9 == 0 && (9 * t + 1) % 9 == 1 && (9 * t + 3) % 9 == 3 && (9 * t + 4) % 9 == 4 && (9 * t + 6) % 9 == 6 && (9 * t + 7) % 9 == 7);
}
proof fn lemma_demo_when(d: Deps, n: int, fw0: FW, k: nat, i: int)
    requires fires(demo(d, n, fw0), k, i), i == 0 || i == 1, ensures i == 0 ==> k % 9 == 0 || k % 9 == 3, i == 1 ==> k % 9 == 6,
{
    let c = k % 9;
    assert((k + 1) % 9 == (if c == 8 { 0 } else { c + 1 }));
}
proof fn lemma_demo_lost(d: Deps, n: int, fw0: FW, t: nat)
    requires sent(demo(d, n, fw0), 9 * t + 4, 0), ensures drop_by((demo(d, n, fw0).s)(9 * t + 5), 1),
{
    assert((9 * t + 5) % 9 == 5); assert(((9 * t + 4) as nat) + 1 == 9 * t + 5);
}
proof fn lemma_demo_gets(d: Deps, n: int, fw0: FW, i: int, m: nat)
    requires wf(d, n), sinv(d, n, abs_w(fw0)), empty_net(fw0), i == 0 || i == 1, sends_after(demo(d, n, fw0), i, m + 3),
    ensures gets_after(demo(d, n, fw0), i, m),
{
    let r = demo(d, n, fw0);
    let k = choose|k: nat| k >= m + 3 && #[trigger] timer_msg(r, k, i);
    lemma_demo_when(d, n, fw0, k, i);
    if k % 9 == 3 {
        let k9 = (k - 3) as nat;
        assert(k9 % 9 == 0 && k9 + 3 == k);
        lemma_demo_first(d, n, fw0, k9); lemma_demo_got(d, n, fw0, k9, i);
        assert(timer_msg_got(r, k9, k9 + 2, i));
    } else { lemma_demo_got(d, n, fw0, k, i); assert(timer_msg_got(r, k, k + 2, i)); }
}
pub open spec fn lost_every_second(r: Run, t: nat) -> bool { sent(r, 9 * t + 4, 0) ==> drop_by((r.s)(9 * t + 5), 1) }
pub open spec fn twice_as_fast(r: Run, t: nat) -> bool { fires(r, 9 * t, 0) && fires(r, 9 * t + 3, 0) && fires(r, 9 * t + 6, 1) }
pub proof fn theorem_assumptions_can_be_met(d: Deps, n: int, fw0: FW)
    requires wf(d, n), sinv(d, n, abs_w(fw0)), empty_net(fw0),
    ensures ({ let r = demo(d, n, fw0);
        &&& (r.f)(0) == fw0 && is_run(d, n, r)
        &&& timer_keeps_firing(r, 0) && timer_keeps_firing(r, 1) && link_fair(r, 0) && link_fair(r, 1)
        &&& (forall|t: nat| #[trigger] twice_as_fast(r, t)) && (forall|t: nat| #[trigger] lost_every_second(r, t)) }),
{
    hide(fires); hide(sent); hide(rstep); hide(timer_msg); hide(timer_msg_got); hide(dfw);
    let r = demo(d, n, fw0);
    assert((r.f)(0) == fw0) by { reveal(dfw); }
    assert forall|j: nat| #[trigger] rstep(d, n, r, j) by { lemma_demo(d, n, fw0, j); }
    assert forall|t: nat| #[trigger] twice_as_fast(r, t) by { lemma_demo_fires(d, n, fw0, t); }
    assert forall|t: nat| #[trigger] lost_every_second(r, t) by { if sent(r, 9 * t + 4, 0) { lemma_demo_lost(d, n, fw0, t); } }
    assert forall|m: nat| #[trigger] fires_after(r, 0, m) by { lemma_demo_fires(d, n, fw0, m); assert(fires(r, 9 * m, 0)); }
    assert forall|m: nat| #[trigger] fires_after(r, 1, m) by { lemma_demo_fires(d, n, fw0, m); assert(fires(r, 9 * m + 6, 1)); }
    assert forall|i: int| 0 <= i < 2 implies #[trigger] link_fair(r, i) by {
        if forall|m: nat| #[trigger] sends_after(r, i, m) {
            assert forall|m: nat| #[trigger] gets_after(r, i, m) by { assert(sends_after(r, i, m + 3)); lemma_demo_gets(d, n, fw0, i, m); }
        }
    }
}
// a new connection between any two documents meets every hypothesis of theorem_samod_own_timers_live at once
pub proof fn theorem_new_connection_meets_all(d: Deps, n: int, fw0: FW)
    requires wf(d, n), s_init(fw0, d, n),
    ensures ({ let r = demo(d, n, fw0);
        &&& sreach(d, n, (r.f)(0), 0) && is_run(d, n, r)
        &&& timer_keeps_firing(r, 0) && timer_keeps_firing(r, 1) && link_fair(r, 0) && link_fair(r, 1)
        &&& exists|m: nat| agree_from(r, m) }),
{
    lemma_sinit(d, n, fw0);
    theorem_assumptions_can_be_met(d, n, fw0);
    theorem_samod_own_timers_live(d, n, demo(d, n, fw0), 0);
}
}
}
