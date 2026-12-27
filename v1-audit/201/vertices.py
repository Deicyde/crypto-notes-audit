"""Finite exact-arithmetic tests for the LP prefix audit. Python 3.10+. """
from fractions import Fraction as F
from itertools import combinations
from math import comb

if not __debug__:
    raise RuntimeError("Assertions required")


def coeff(n, w, j):
    return sum((-1)**r * comb(w, r) * comb(n-w, j-r)
               for r in range(j+1))


def solve(eqns, m):
    # Each inequality is a constant followed by m variable coefficients.
    rows = [[F(x) for x in eq] for eq in eqns]
    for i in range(m):
        j = next((j for j in range(i,m) if rows[j][i+1]), None)
        if j is None:
            return None
        rows[i], rows[j] = rows[j], rows[i]
        rows[i] = [x/rows[i][i+1] for x in rows[i]]
        for j in range(m):
            if i == j:
                continue
            c = rows[j][i+1]
            if c:
                rows[j] = [x-c*y for x,y in zip(rows[j],rows[i])]
    return [-row[0] for row in rows]


def finite(n, a, d):
    size = sum(a[:n+1])
    assert size > 0
    # Multiply the two binomial expansions independently, with exact rationals.
    B = [F(0)]*(n+3)
    for w in range(n+1):
        for i in range(n-w+1):
            for j in range(w+1):
                B[i+j] += a[w]*comb(n-w,i)*comb(w,j)*(-1)**j/size
    assert B[0]==1 and B[n+1:]==[0,0] and sum(B)==2**n/size
    ok = (a[0]==1 and min(a[:n+1]) >= 0 and min(B)>=0 and
          all(not a[i] for i in range(1,n+1) if i < d))
    return ok, size, B


def case(n,d):
    free = range(max(1,d),n+1)
    m = len(free)
    weights = [0,*free]
    rows = [[int(w==i) for w in weights] for i in free]
    rows += [[coeff(n,w,j) for w in weights] for j in range(1,n+1)]
    vertices = set()
    for selected in combinations(rows,m):
        x = solve(selected,m)
        if x is None:
            continue
        if any(row[0]+sum(c*v for c,v in zip(row[1:],x))<0 for row in rows):
            continue
        vec = [F(1)]+[F(0)]*n
        for w,v in zip(free,x):
            vec[w] = v
        vertices.add(tuple(vec))
    assert vertices
    for v in vertices:
        test = finite(n,v,d)
        assert test[0] and 1 <= test[1] <= 2**n
        for tail in (F(-1), F(0), F(1)):
            a = (*v, tail)
            assert finite(n,a,d) == test
            full = test[0] and min(a)>=0 and all(not a[i] for i in range(1,len(a)) if i < d)
            assert full==(tail>=0)
            # Outside the finite vector the Erasure comparison has zero target.
            expected = test[1] * comb(n,n+1) / 2**n
            assert (abs(tail-expected) <= F(1,3)*expected)==(tail==0)
    return len(vertices), max(map(sum,vertices))


count=0
for n in range(8):
    values = []
    for d in range(n+2):
        k, value = case(n,d)
        count+=k
        values.append(value)
    assert values[0]==2**n and values[-1]==1
    assert all(x>=y for x,y in zip(values,values[1:]))
    print(f"N={n}, d=0,...,{n+1}, maxima:", ", ".join(map(str,values)))
assert values[3]==16
print(f"44 programs, {count} vertices counted by program; tested tails -1, 0, +1.")
