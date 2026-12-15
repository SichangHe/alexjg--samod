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
