"""Finite, exact checks for Note 183. Python 3 standard library."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod

if not __debug__:
    raise RuntimeError("Run without -O so that checks are enabled")


def partition(delta, q, vertices):
    """One-dimensional grid or a restriction. A single color is legal here."""
    p = 4 / delta
    assert (q-1)**p.denominator < 2**p.numerator <= q**p.denominator
    assert len(set(vertices)) == len(vertices) and all(0 <= v < q for v in vertices)
    assert 0 < delta/2 < 1
    mu = Q(q*q-1, 6)
    kept, groups = set(), defaultdict(list)
    for u, v in product(vertices, repeat=2):
        rho = (u-v)**2
        if abs(rho-mu) >= delta/4:
            kept.add((u, v))
        else:
            groups[(u+v, rho, 0)].append((u, v))
    label = {p: i for i, M in groups.items() for p in M}
    cross = defaultdict(list)
    for u, v in kept:
        for a, b in product(vertices, repeat=2):
            if (u,b) != (a,v) and (u,b) in label and label.get((a,v)) == label[(u,b)]:
                cross[(u,v)].append((a,b))
        assert len(cross[(u,v)]) <= len(vertices)
    for M in groups.values():
        for (u,b), (a,v) in product(M, repeat=2):
            if (u,b) != (a,v):
                assert u != a and v != b and (u,v) in kept and (a,b) in cross[(u,v)]
    return kept, list(groups.values()), cross


# Avoid a fourth-power scan of the large grid. The half-integer mean alone
# forces all integer squared distances outside this open interval.
delta, q = Q(1,2), 256
assert 2**8 == q and 4/delta == 8
mu = Q(q*q-1,6)
assert mu.denominator == 2 and delta/4 < Q(1,2)
assert all(abs((u-v)**2 - mu) >= delta/4 for u,v in product(range(q), repeat=2))
print(f"delta=1/2, m=1, q={q}, mean={mu}, kept={q*q}/{q*q}, batches=0")
delta, q = Q(5,7), 49
kept, groups, cross = partition(delta, q, range(q))
assert (len(kept), len(groups), sum(map(len, cross.values()))) == (2343, 29, 58)
print("delta=5/7, m=1, q=49, kept=2343/2401, 29 nonempty batches, 58 ordered cross terms")


def symbolic(K, vertices):
    # Distinguish every independent part-edge variable, even when two part
    # vertices have equal labels. Compare coefficients for fixed x,y,z.
    kept, groups, cross = partition(delta, q, vertices)
    k, n = 3*K, len(vertices)
    counts = [0,0,0]
    for rest in product(vertices, repeat=k-2):
        x = list(enumerate(rest[:K], 2))
        y = list(enumerate(rest[K:2*K-1], K+2))
        z = list(enumerate(rest[2*K-1:], 2*K+1))
        assert len(x) == K and len(y) == len(z) == K-1

        def edges(u, other):
            return [(u,v) for v in other]

        def term(*parts):
            ans = tuple(sorted(e for piece in parts for e in piece))
            assert len(ans) == comb(k,2)
            return ans

        T = list(combinations(x+y+z, 2))
        coeff = Counter()
        for u,v in product(vertices, repeat=2):
            coeff[tuple(combinations([(0,u),(1,v)]+x+y+z, 2))] -= 1
            counts[0] += 1
        # Expand the batch main term, keeping its order.
        for M in groups:
            for (u,b), (a,v) in product(M, repeat=2):
                U,V,U2,V1 = (0,u),(1,v),(0,a),(1,b)
                A = edges(U,x+y) + edges(V1,y)
                B = edges(V,x+z) + edges(U2,z) + [(U2,V)]
                coeff[term(T,A,B)] += 1
                counts[1] += 1
        # Independently expand the signed correction G * Q.
        for u,v in kept:
            U,V = (0,u),(1,v)
            G = T + edges(U,x+y) + edges(V,x+z)
            for a,b in cross[(u,v)]:
                coeff[term(G,[((0,a),V)],edges((1,b),y),edges((0,a),z))] -= 1
                counts[2] += 1
            coeff[term(G,[(U,V)],edges(V,y),edges(U,z))] += 1
        assert all(c == 0 for c in coeff.values())
    assert counts[0] == n**k and counts[2] > 0
    print(f"Polynomial identity k={k}, n={n}, target/main/ordered-cross monomials={counts}, all coefficient residuals zero")


for K, vertices in [(2,(0,1,20,21,40,41)), (3,(0,20,40)), (4,(0,20))]:
    symbolic(K, vertices)

assert all(prod(bits) == bits[0]**2 * prod(bits[1:]) for bits in product(range(2), repeat=15))
print("All 32768 Boolean values of the two distinct 15-variable monomials agree")

# At this legal delta the second displayed saving is smaller than the first.
gamma = Q(1,4)
d = gamma * (1-Q(1,10**30))
t = 4/d - 16
assert 0 < t < Q(1,2**16)  # convexity gives 2^t <= 1+t
q0 = 2**16+1
assert q0 < 2**17  # log q < 17
row_lower = (d/2)**2 * gamma / (2 * q0**4 * 17)
assert 0 < gamma-d < row_lower
print("Bottleneck example q=65537, ratio of kept-row saving to batch saving is >", int(row_lower/(gamma-d)))

# Every addition of a missing edge to the split graph creates a single clique.
for n in range(2,11):
    for k in range(2,n+1):
        core = set(range(k-2))
        missing = set(combinations(range(k-2,n),2))
        assert len(missing) == comb(n-k+2,2)
        for extra in [None] + sorted(missing):
            found = [s for s in combinations(range(n), k)
                     if all(a in core or b in core or (a,b) == extra for a,b in combinations(s,2))]
            assert len(found) == int(extra is not None)
print("Split-graph negative instances and all one-edge changes checked for 2 <= k <= n <= 10")
