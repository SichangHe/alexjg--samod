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
