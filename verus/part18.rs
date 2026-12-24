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
    lemma_unmark(bloom);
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
