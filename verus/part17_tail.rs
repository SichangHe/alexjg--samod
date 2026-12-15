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
