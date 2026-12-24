# longest.py: python3 longest.py < explore.py
# Print one small sync run, and the longest possible run (over every delivery order and Bloom filter) for a few small cases.
import sys
ns = {}
exec(sys.stdin.read().split("def analyze")[0], ns)
mk, init, run = ns['mk'], ns['init'], ns['run']
sys.setrecursionlimit(100000)
F = lambda *x: frozenset(x)
def trace(deps, d0, d1):
    closure, heads, gen, recv, _ = mk(len(deps), deps)
    P = [init(d0), init(d1)]; Q = [[], []]; c = 0
    def g(w):
        P[w], m = gen(P[w], P[w]['doc'] - closure(P[w]['shared']))
        if m: Q[w].append(m); print("    ", 'AB'[w], "sends heads", sorted(m[0]), "need", sorted(m[1]), "changes", sorted(m[3]))
        else: print("    ", 'AB'[w], "sends nothing")
    g(0); g(1)
    while Q[0] or Q[1]:
        w = c % 2 if Q[1 - c % 2] else 1 - c % 2
        c += 1; P[w] = recv(P[w], Q[1 - w].pop(0)); print(c, 'AB'[w], "receives; has", sorted(P[w]['doc'])); g(w)
    print("deliveries:", c)
def longest(deps, d0, d1):
    r = run(len(deps), deps, d0, d1, 0)
    if r[0] == 'BIG': return 'too many states'
    e = r[1]; memo = {}; on = set()
    def L(k):
        if k in memo: return memo[k]
        assert k not in on, "endless run"
        on.add(k); memo[k] = max([1 + L(x) for x, _ in e[k]], default=0); on.discard(k); return memo[k]
    m = max(L(k) for k in e)
    assert all(r[0][k][0]['doc'] == r[0][k][1]['doc'] for k in e if not e[k]), "ends with different documents"
    return "longest run %d deliveries, %d states" % (m, len(e))
trace([F(), F()], F(0), F(1))
for name, a in [("{0} and {1}, independent", ([F(), F()], F(0), F(1))), ("{} and {0}", ([F()], F(), F(0))),
                ("{0} and {0,1}, 1 after 0", ([F(), F(0)], F(0), F(0, 1))), ("{} and {0,1}, 1 after 0", ([F(), F(0)], F(), F(0, 1))),
                ("{0,1} and {0,2}, both after 0", ([F(), F(0), F(0)], F(0, 1), F(0, 2)))]:
    print(name + ":", longest(*a), flush=True)
