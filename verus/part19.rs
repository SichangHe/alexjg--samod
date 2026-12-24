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
pub open spec fn allowed(st: SStep) -> bool { !(st is Edit) && !(st is Fresh) && !(st is Reconnect) && !(st is Forget) }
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
