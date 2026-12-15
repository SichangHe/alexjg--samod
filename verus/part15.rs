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
