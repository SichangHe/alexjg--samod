import itertools, sys
from functools import lru_cache
# model transcription of model_base.rs (gen/recv/hashes_to_send), FIFO + eager generate
def mk(n, deps):
    D=deps
    def closure(h):
        r=set(h)
        ch=True
        while ch:
            ch=False
            for y in list(r):
                for x in D[y]:
                    if x not in r: r.add(x); ch=True
        return frozenset(r)
    def heads(s):
        return frozenset(c for c in s if not any(c in D[c2] for c2 in s))
    def missing(s,q,start):
        r=set(start)-set(s)
        ch=True
        while ch:
            ch=False
            for y in list(r):
                if y in q:
                    for x in D[y]:
                        if x not in s and x not in r: r.add(x); ch=True
        return frozenset(r-set(q))
    def must_reset(p):
        th=p['their_have']
        return th is not None and len(th)>0 and not th[0][0]<=p['doc']
    def hts(s,have,need):
        need2=frozenset(need)&s
        if len(have)==0: return need2
        ls=frozenset().union(*[h[0] for h in have])
        hs=s-closure(ls)
        miss=frozenset(h for h in hs if all(h not in x[1] for x in have))
        sent=frozenset(h for h in hs if closure([h])&miss)
        return need2|sent
    def send_set(p):
        if p['their_have'] is not None and p['their_need'] is not None:
            return hts(p['doc'],p['their_have'],p['their_need'])-p['sent']
        return frozenset()
    def gen(p,bloom,whole=False):
        oh=heads(p['doc'])
        need=missing(p['doc'],p['queue'],p['their_heads'] or frozenset())
        have=((closure_ls(p),bloom),) if need<=(p['their_heads'] or frozenset()) else ()
        if must_reset(p):
            return p,(oh,frozenset(),(),frozenset())
        send=send_set(p)
        chg=send
        if whole and (p['their_heads']==frozenset() or send): send=p['doc'];chg=p['doc']|p['queue']  # the saved document
        if p['lsh']==oh and p['hr'] and ((p['their_heads']==oh and not send) or p['inflight']):
            return p,None
        p2=dict(p); p2.update(lsh=oh,sent=p['sent']|send,inflight=True,hr=True,nr=False)
        return p2,(oh,need,have,chg)
    def closure_ls(p): return p['shared']
    def drain(s,pool):
        s=set(s); ch=True
        while ch:
            ch=False
            for c in pool:
                if c not in s and D[c]<=s: s.add(c); ch=True
        return frozenset(s)
    def recv(p,m):
        mh,mneed,mhave,mchg=m
        before=heads(p['doc'])
        pool=p['queue']|mchg
        s2=drain(p['doc'],pool) if mchg else p['doc']
        newheads=heads(s2)
        sh1=((newheads-before)|(p['shared']&newheads)) if mchg else p['shared']
        known=mh&s2
        sent1=p['sent']-closure(known)
        lsh1=mh if (not mchg and mh==before) else p['lsh']
        allk=known==mh
        sh2=mh if allk else sh1|known
        wipe=allk and not mh
        q=dict(p); q.update(doc=s2,queue=pool-s2,shared=sh2,lsh=frozenset() if wipe else lsh1,
            their_heads=mh,their_have=mhave,their_need=mneed,sent=frozenset() if wipe else sent1,inflight=False)
        return q
    return closure,heads,gen,recv,drain
def init(doc):
    return dict(doc=doc,queue=frozenset(),shared=frozenset(),lsh=frozenset(),their_heads=None,their_have=(),their_need=None,sent=frozenset(),inflight=False,hr=False,nr=False)
def key(p): return tuple(sorted((k,tuple(sorted(v)) if isinstance(v,frozenset) else v) for k,v in p.items()))
def run(n,deps,d0,d1,mode):
    closure,heads,gen,recv,drain=mk(n,deps)
    univ=range(n)
    def blooms(p):
        base=p['doc']-closure(p['shared'])
        rest=[x for x in univ if x not in base]
        for r in range(len(rest)+1):
            for c in itertools.combinations(rest,r):
                yield base|frozenset(c)
    def do_gen(p,q):
        res=[]
        # first check whether None independent of bloom
        for b in blooms(p):
            for whole in (False,True):
                p2,m=gen(p,b,whole)
                res.append((p2,q+((m,) if m else ())))
        return res
    start=[]
    # initial: both gen
    P0=init(d0);P1=init(d1)
    st=[]
    for a,qa in do_gen(P0,()):
        for b,qb in do_gen(P1,()):
            st.append((a,b,qa,qb))
    seen={};todo=[]
    def K(s): return (key(s[0]),key(s[1]),s[2],s[3])
    for s in st:
        k=K(s)
        if k not in seen: seen[k]=s; todo.append(k)
    edges={}
    while todo:
        k=todo.pop(); a,b,qa,qb=seen[k]
        out=[]
        peers=[a,b]; qs=[qa,qb]
        for who in (0,1):
            if qs[1-who]:
                m=qs[1-who][0]
                p2=recv(peers[who],m)
                rest=qs[1-who][1:]
                for p3,qn in do_gen(p2,qs[who]):
                    np=list(peers); nq=list(qs)
                    np[who]=p3; nq[who]=qn; nq[1-who]=rest
                    out.append(((np[0],np[1],nq[0],nq[1]),who))
        edges[k]=[]
        for s,w in out:
            kk=K(s)
            if kk not in seen: seen[kk]=s; todo.append(kk)
            edges[k].append((kk,w))
        if len(seen)>200000: return 'BIG',None
    return seen,edges
def analyze(n,deps,d0,d1):
    seen,edges=run(n,deps,d0,d1,0)
    if seen=='BIG': return 'BIG'
    bad=[]
    for k,s in seen.items():
        a,b,qa,qb=s
        if not edges[k] and a['doc']!=b['doc']: bad.append(('stuck',s))
    # cycles with unequal docs: any cycle in graph among unequal states
    # tarjan-lite: find SCC with edges
    import sys
    sys.setrecursionlimit(1000000)
    idx={};low={};on=set();stack=[];sccs=[];c=[0]
    def sc(v):
        idx[v]=low[v]=c[0];c[0]+=1;stack.append(v);on.add(v)
        for w,_ in edges[v]:
            if w not in idx: sc(w);low[v]=min(low[v],low[w])
            elif w in on: low[v]=min(low[v],idx[w])
        if low[v]==idx[v]:
            comp=[]
            while True:
                w=stack.pop();on.discard(w);comp.append(w)
                if w==v:break
            sccs.append(comp)
    for v in list(seen):
        if v not in idx: sc(v)
    for comp in sccs:
        cs=set(comp)
        if len(comp)>1 or any(w in cs for w,_ in edges[comp[0]]):
            s=seen[comp[0]]
            if s[0]['doc']!=s[1]['doc']: bad.append(('cycle',s,len(comp)))
    return bad,len(seen)
if __name__=="__main__":
    n=int(sys.argv[1])
    tot=0
    for dbits in itertools.product(*[ [frozenset(x) for r in range(c+1) for x in itertools.combinations(range(c),r)] for c in range(n)]):
        deps=list(dbits)
        # closed subsets
        subs=[frozenset(x) for r in range(n+1) for x in itertools.combinations(range(n),r)]
        closed=[s for s in subs if all(deps[c]<=s for c in s)]
        for d0 in closed:
            for d1 in closed:
                if d0==d1: continue
                r=analyze(n,deps,d0,d1)
                tot+=1
                if r=='BIG': print('BIG',deps,d0,d1); continue
                bad,sz=r
                if bad:
                    print('BAD',[sorted(x) for x in deps],sorted(d0),sorted(d1),bad[0][0],len(bad))
                    s=bad[0][1]
                    print('  ',s)
                    sys.exit()
    print('ok',tot)
