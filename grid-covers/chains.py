"""Small direct checks of the trace group and ring in Chains.md."""
from collections import Counter
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def small(p,j):
    # Entries are coefficient vectors modulo z^j. Right multiplication by
    # u_1(1) and u_2(1) adds z times one column to the other.
    zero = (0,)*j
    unit = (1,)+(0,)*(j-1)
    I = (unit,zero,zero,unit)

    def add(x,y):
        return tuple((a+b)%p for a,b in zip(x,(0,)+y))

    def step(g,i):
        a,b,c,d = g
        if i==1:
            return (a,add(b,a),c,add(d,c))
        return (add(a,b),b,add(c,d),d)

    def pos(g):
        return g[1][1],g[2][1]

    D = {I}
    queue = [I]
    for g in queue:
        for i in (1,2):
            new = step(g,i)
            a,b = pos(g)
            assert pos(new) == ((a+(i==1))%p,(b+(i==2))%p)
            if new not in D:
                D.add(new)
                queue.append(new)
    assert len(D) <= p**(3*(j-1))
    counts = Counter(map(pos,D))
    assert set(counts)==set(product(range(p),repeat=2))
    assert set(counts.values())=={len(D)//(p*p)}

    def partition(i):
        labels = {}
        for g in queue:
            if g in labels:
                continue
            cur = g
            group = []
            for _ in range(p):
                assert cur not in labels
                group.append(pos(cur))
                labels[cur] = g
                cur = step(cur,i)
            assert cur == g and len(set(group))==p
            assert len({xy[2-i] for xy in group})==1
        return labels

    rows,cols = partition(1),partition(2)
    assert len(set(rows.values())) == len(set(cols.values())) == len(D)//p
    edges = {(rows[g],cols[g]) for g in D}
    assert len(edges)==len(D)
    # Connectivity follows by a direct traversal of the incidence graph.
    adj = {}
    for x,y in edges:
        adj.setdefault((0,x),set()).add((1,y))
        adj.setdefault((1,y),set()).add((0,x))
    pending=[(0,I)]
    seen=set(pending)
    for v in pending:
        assert len(adj[v])==p
        for w in adj[v]-seen:
            pending.append(w)
            seen.add(w)
    assert len(seen)==len(adj)
    if p==2:
        assert len(D)==2*(1 << (j-1).bit_length())
    return len(D),counts[0,0]


def binary_orders():
    # Polynomial entries over F2 represented by coefficient bit masks.
    # Compute unreduced dyadic powers of R, then read off their valuations.
    def times(a,b):
        out = 0
        while b:
            low = b & -b
            out ^= a << (low.bit_length()-1)
            b ^= low
        return out

    def square(M):
        a,b,c,d = M
        return (times(a,a)^times(b,c), times(a,b)^times(b,d),
                times(c,a)^times(d,c), times(c,b)^times(d,d))

    def first(M):
        a,b,c,d=M
        bits = (a^1)|b|c|(d^1)
        assert bits
        return (bits & -bits).bit_length()-1

    R = (5,2,2,1)
    vals=[]
    for e in range(14):
        vals.append(first(R))
        assert vals[-1] == 1 << e
        R = square(R)
    levels=[]
    for j in range(2,8193):
        order=1 << next(e for e,v in enumerate(vals) if v>=j)
        t=order//2
        assert t<j<=2*t
        if t==2048:
            levels.append(j)
    assert levels==list(range(2049,4097))
    print("Binary ring orders checked for 2 <= j <= 8192. The 2048-sheet levels are exactly 2049..4096.")


if __name__=="__main__":
    for p,last in ((2,12),(3,6),(5,4)):
        sizes=[small(p,j) for j in range(2,last+1)]
        print(f"p={p}, j=2..{last}, (group order, sheets): {sizes}")
    binary_orders()
