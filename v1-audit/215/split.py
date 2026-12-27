"""Check tight partitions and exact target boundaries on both graph families."""
from fractions import Fraction as F
from itertools import product
from math import floor, lcm

if not __debug__:
    raise RuntimeError("Enable assertions")

def partitions(n):
    if n == 1:
        yield (0,)
        return
    for p in partitions(n-1):
        for last in range(max(p)+2):
            yield p+(last,)

def graph(n,m):
    for j in range(1,n):
        parents = list(range(j)) if not m else [0]+[j-1]*(m-1)
        for i in parents:
            yield j,i,F(1,len(parents))

def check_parts(n,m):
    edges = list(graph(n,m))
    den = lcm(*(s.denominator for _,_,s in edges))
    weighted = [(j,i,int(s*den)) for j,i,s in edges]
    tight = set()
    count = 0
    for p in partitions(n):
        count += 1
        cost = sum(w for j,i,w in weighted if p[i]!=p[j])
        assert cost >= max(p)*den
        if cost == max(p)*den:
            tight.add(p)
    assert tight == {(0,)*k+tuple(range(1,n-k+1)) for k in range(1,n+1)}
    return count

def solve(n,m,d):
    edges = list(graph(n,m))
    shifts = [F(2*k-7,11) for k in range(len(edges))]
    count = 0
    for digits in product(range(d),repeat=n-1):
        ys = [F(-sum(digits),d)]+[F(x,d) for x in digits]
        bal = [F(0)]*n
        for (j,i,_),v in zip(edges,shifts):
            bal[j] += v
            bal[i] -= v
        for j in reversed(range(1,n)):
            u = ys[j]-bal[j]
            t = u-floor(u+F(1,2))
            for (v,i,s),z in zip(edges,shifts):
                if v == j:
                    h = z+s*t
                    assert z-s/2 <= h <= z+s/2
                    bal[j] += h-z
                    bal[i] -= h-z
        assert all((x-y).denominator == 1 for x,y in zip(ys,bal))
        count += 1
    return count

for m in (0,2,3):
    print("simple" if m==0 else f"m={m}",
          "partitions n=2..8:",sum(check_parts(n,m) for n in range(2,9)),
          "targets n=5 denominator 6:",solve(5,m,6))
