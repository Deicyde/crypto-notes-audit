"""Exact basis and coefficient tests for the finite Delsarte program."""
from fractions import Fraction as F
from itertools import combinations
from math import comb

if not __debug__:
    raise RuntimeError("Run without -O")


def coeff(n, j, w):
    return sum((-1)**i * comb(w, i) * comb(n-w, j-i) for i in range(j+1))


def matrix(n):
    return [[coeff(n, j, w) for w in range(n+1)] for j in range(n+1)]


def det(a):
    # Fraction-free elimination, including row swaps and the empty minor.
    u = [row[:] for row in a]
    sign = prev = 1
    for col in range(len(u)):
        row = next((i for i in range(col, len(u)) if u[i][col]), None)
        if row is None:
            return 0
        if row != col:
            u[col], u[row] = u[row], u[col]
            sign *= -1
        pivot = u[col][col]
        for i in range(col+1, len(u)):
            for j in range(col+1, len(u)):
                z = u[i][j]*pivot - u[i][col]*u[col][j]
                assert z % prev == 0
                u[i][j] = z // prev
        prev = pivot
    return sign * prev


def quotient(k, rows, cols):
    n, r = len(k)-1, len(rows)
    assert r == len(cols)
    d = abs(det([[k[j][w] for w in cols] for j in rows]))
    factor = 2**(r*(r-1)//2)
    assert d % factor == 0
    t = min(r, n+1-r)
    assert d // factor <= 2**(t*(2*n+1-t)//2)
    return d // factor


def all_minors(end):
    count = 0
    for n in range(end+1):
        k = matrix(n)
        for j in range(n+1):
            for w in range(n+1):
                assert k[j][w] == sum((-2)**i * comb(n-i,j-i) * comb(w,i)
                                      for i in range(j+1))
        for r in range(n+2):
            subsets = list(combinations(range(n+1), r))
            for rows in subsets:
                for cols in subsets:
                    quotient(k, rows, cols)
                    count += 1
    print(f"Checked triangular factorization and {count} minors at N=0..{end}")


def solve(k, d):
    # Maximize the sum of positive bins subject to -Kx + slack = h.
    n = len(k)-1
    free = list(range(d, n+1))
    m = len(free)
    rows = [[F(-k[j][w]) for w in free] + [F(j == i) for i in range(1,n+1)]
            + [F(k[j][0])] for j in range(1,n+1)]
    costs = [F(1)]*m + [F(0)]*(n+1)
    basic = list(range(m, m+n))
    # Bland's rule. Only the returned certificates are used for optimality.
    while True:
        enter = next((i for i, a in enumerate(costs[:-1]) if a > 0), None)
        if enter is None:
            break
        _, _, leave = min((r[-1]/r[enter], basic[i], i)
                          for i,r in enumerate(rows) if r[enter] > 0)
        pivot = rows[leave]
        pivot = [a/pivot[enter] for a in pivot]
        for i, row in enumerate([*rows, costs]):
            if i == leave or not row[enter]:
                continue
            row[:] = [a - row[enter]*b for a,b in zip(row, pivot)]
        rows[leave] = pivot
        basic[leave] = enter
    W = [w for i,w in enumerate(free) if i in basic]
    J = [j for j in range(1,n+1) if m+j-1 not in basic]
    q = quotient(k, J, W)
    assert q > 0
    P = [q] + [0]*n
    Q = [q] + [0]*n
    for w in W:
        P[w] = quotient(k, J, [0 if u == w else u for u in W])
        assert P[w] == q * rows[basic.index(free.index(w))][-1]
    for j in J:
        Q[j] = quotient(k, [0 if i == j else i for i in J], W)
        assert Q[j] == -q*costs[m+j-1]
    return P, Q


def verify(n, d, P, Q):
    q = P[0]
    assert len(P) == len(Q) == n+1 and q == Q[0] and q > 0
    h = (n+1)//2
    assert min(P+Q) >= 0 and max(P+Q) <= 2**(h*(2*n+1-h)//2)
    assert not any(P[1:d])
    # Expand the paper's products by multiplying linear factors, separately
    # from the binomial formula used in the simplex tableau.
    for w, p in enumerate(P):
        u = [1]
        for i in range(n):
            s = -1 if i < w else 1
            u = [a+s*b for a,b in zip(u+[0], [0]+u)]
        total = sum(a*b for a,b in zip(Q, u))
        if w == 0:
            val = total
            assert total == sum(P)
            dual = [p*a for a in u]
        else:
            assert w < d or total <= 0
            assert total*p == 0
            dual = [a+p*b for a,b in zip(dual, u)]
    assert min(dual) >= 0
    assert all(a*b == 0 for a,b in zip(dual[1:], Q[1:]))
    assert dual[0] == val and sum(dual) == q*2**n
    return F(val, q)


def programs(end):
    count = fractional = 0
    for n in range(end+1):
        k = matrix(n)
        for d in range(1, n+2):
            P, Q = solve(k, d)
            optimum = verify(n, d, P, Q)
            count += 1
            fractional += int(optimum.denominator > 1)
            if (n,d) in [(0,1), (9,3), (10,4), (12,5), (16,7), (20,6)]:
                print(f"N={n} d={d} optimum={optimum} P={P} Q={Q}")
    print(f"Verified {count} pairs of certificates at N=0..{end}, "
          f"including {fractional} nonintegral optima")


all_minors(7)
programs(20)
