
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
// What a call of receive_sync_message does. Ok: the model's `recv`; if the message carries the flag SYNC_RESET, the receiver first
// forgets what it sent (`tmo`; recv clears in_flight anyway). Err: the documents' applied changes stay, waiting changes may be
// lost, in_flight is cleared, and sent_hashes is cleared if the message carries SYNC_RESET.
pub open spec fn recv_conf(d: Deps, n: int, p0: Peer, m: Msg, p1: Peer, ok: bool) -> bool {
    if ok { drain_ok(d, p0.doc, p0.queue.union(m.changes), p1.doc)
                && bounded(p0.queue.union(m.changes), n) && (m.changes == ISet::<int>::empty() ==> p1.doc == p0.doc)
                && (p1 == recv(d, n, p0, m, p1.doc) || p1 == recv(d, n, tmo(p0), m, p1.doc)) }
    else { p1.queue.subset_of(p0.queue)
                && (p1 == Peer { in_flight: false, sent_hashes: ISet::empty(), queue: p1.queue, ..p0 } || p1 == Peer { in_flight: false, queue: p1.queue, ..p0 }) }
}
}
