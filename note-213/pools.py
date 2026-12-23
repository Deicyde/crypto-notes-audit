"""Note 213. Exhaustive finite checks, no external dependencies. Python 3.10+."""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import gcd


def test_small_exceptions():
    # A product can be periodic but cover nothing, even in a valid pool.
    c = [1, 0, 0]
    rows = [tuple(c)]
    for _ in range(4):
        c = [(c[(i-1) % 3] - c[i]) % 3 for i in range(3)]
        rows.append(tuple(c))
    assert rows[2] == (1, 1, 1) and rows[3] == rows[4] == (0, 0, 0)
    print('F3, coefficients of (X-1)^k at 0,1,2 for k=0,...,4:', rows)

    # Replacing a multiset by its support loses sums, already for F3.
    assert {i % 3 for i in range(5)} == set(range(3))
    assert {i % 3 for i in range(2)} != set(range(3))

    # In F4, encode 0,1,alpha,alpha+1 by the two bits. Addition is xor.
    def sums(options, num):
        reached = {0}
        for _ in range(num):
            reached = {x ^ y for x in reached for y in options}
        return reached
    assert sums((0, 1), 6) == {0, 1}
    assert sums((0, 1, 2), 4) == set(range(4))
    assert {i % 4 for i in range(7)} == set(range(4))
    print('Six copies of 1 give all of Z/4 and only {0,1} in F4')
    print('Four copies with allowed coefficients {0,1,alpha} give all of F4')

    # A nonzero, nonunit determinant does not give a Z/4 basis.
    assert gcd(2, 4) == 2
    assert (1, 0) not in {(2*i % 4, j % 4) for i in range(7) for j in range(7)}
    print('Six copies of diag(2,1) modulo 4 cannot give (1,0)')

    for q in range(3, 42, 2):
        sums = {((i + x + y) % q, (j + x - y) % q)
                for x, y in product(range(2), repeat=2)
                for i, j in product(range(q-1), repeat=2)}
        assert (0, q-1) not in sums
    print('Odd-modulus lower-bound example misses (0,-1) for q=3,5,...,41')


def plane(q, p):
    # Unit determinant is exact for 2 by 2 matrices over Z/q.
    vectors = list(product(range(q), repeat=2))
    def neg(v):
        return tuple(-x % q for x in v)
    def add(a, b):
        return ((a[0] + b[0]) % q, (a[1] + b[1]) % q)
    def basis(a, b):
        return gcd(a[0]*b[1] - a[1]*b[0], q) == 1
    def canonical(v):
        return min(v, neg(v))
    ordered = [(a,b) for a,b in product(vectors, repeat=2) if basis(a,b)]
    bases = sorted({tuple(sorted((canonical(a),canonical(b)))) for a,b in ordered})
    assert all(basis(*b) for b in bases)
    k = 2*(q-1)
    pools = {tuple(sorted(v for b in bb for v in b))
             for bb in combinations_with_replacement(bases, k)}
    sizes = sorted({len(pool) for pool in pools})
    assert sizes == [2*k]

    @lru_cache(None)
    def sums(pool):
        if not pool:
            return frozenset([(0,0)])
        prev = sums(pool[:-1])
        return prev | {add(x,pool[-1]) for x in prev}

    @lru_cache(None)
    def ring(pool):
        # Expand in the group algebra over the prime field.
        if not pool:
            return {(0,0):1}
        out = {}
        for x,c in ring(pool[:-1]).items():
            y = add(x,pool[-1])
            out[y] = (out.get(y,0)+c) % p
            out[x] = (out.get(x,0)-c) % p
        return {x:c for x,c in out.items() if c}

    @lru_cache(None)
    def top(pool):
        # Coefficients by x-degree for a homogeneous polynomial in x,y.
        a = [1]
        for u,v in pool:
            a = [((a[j]*v if j < len(a) else 0) + (a[j-1]*u if j else 0)) % p
                 for j in range(len(a)+1)]
        assert len(pool) == k
        return a[q-1]

    # Test equality of the complete group-ring product with the predicted
    # scalar multiple of the sum of all group elements for every candidate.
    candidates = {U for pool in pools for U in combinations(pool,k)}
    good = set()
    for U in candidates:
        c = top(U)
        assert ring(U) == ({x:c for x in vectors} if c else {})
        if c:
            assert len(sums(U)) == q*q
            good.add(U)
    erasures = set()
    for pool in pools:
        assert len(sums(pool)) == q*q
        assert any(U in good for U in combinations(pool,k))
        for i in range(len(pool)):
            erasures.add(pool[:i]+pool[i+1:])
    for smaller in erasures:
        assert len(sums(smaller)) == q*q
    print(f'Z/{q} plane, {k} bases: {len(ordered)} ordered invertible matrices, '
          f'{len(bases)} up to column signs and order, {len(pools)} distinct pooled multisets')
    print(f'  {len(erasures)} distinct one-deletion multisets all cover, '
          f'{len(good)}/{len(candidates)} full-length candidates have nonzero coefficient')
    print('  Every pool contains a nonzero full product. All its coefficients agree with the linear-form calculation.')

    @lru_cache(None)
    def span(B):
        result = {(0,0)}
        for u in B:
            result = {add(v,(i*u[0],i*u[1])) for v in result for i in range(q)}
        return tuple(sorted(result))

    @lru_cache(None)
    def nonzero(B, H):
        out = {}
        for x,c in ring(B).items():
            coset = min(add(x,h) for h in H)
            out[coset] = (out.get(coset,0)+c) % p
        return any(out.values())

    @lru_cache(None)
    def climb(levels):
        assert all(levels)  # any empty intermediate level is a gap
        lower = ()
        branches = []
        for j,layer in enumerate(levels):
            H = span(lower)
            target = levels[j+1] if j+1 < len(levels) else ()
            assert nonzero(target,H)
            for v in sorted(set(layer)):
                enlarged = tuple(sorted(target+(v,)))
                if not nonzero(enlarged,H):
                    continue
                rest = list(layer)
                rest.remove(v)
                child = levels[:j]+(tuple(rest),enlarged)+levels[j+2:]
                assert all(child), ('reachable gap', levels, child)
                branches.append(child)
            lower = tuple(sorted(lower+layer))
        if not branches:
            # Terminal layers of positive index alone must cover.
            assert len(sums(tuple(sorted(v for layer in levels[1:] for v in layer)))) == q*q
        return max((1+climb(child) for child in branches), default=0)
    longest = max(climb((pool,)) for pool in pools)
    print(f'  All {climb.cache_info().currsize} reachable states checked, no gap, maximum {longest} moves')


def two_copies():
    # F2 in dimension one. At each positive level there is room for at
    # most one occurrence and none if a lower nonadjacent level is occupied.
    def legal(L):
        return all(L.count(i) <= 1 and (i not in L or min(L) >= i-1)
                   for i in range(1,max(L)+1))
    reachable = {(0,0)}
    for _ in range(4):
        for L in tuple(reachable):
            for j in range(2):
                child = tuple(sorted((L[j]+1,L[1-j])))
                if legal(child):
                    reachable.add(child)
    feasible = {L for L in combinations_with_replacement(range(3),2) if legal(L)}
    optimum = max(feasible,key=sum)
    assert reachable == {(0,0),(0,1)} and optimum == (1,2)
    assert all(legal((h,)) for h in range(101))
    print(f'F2 line: reachable={sorted(reachable)}, feasible under ceiling 2={sorted(feasible)}, maximizing={optimum}')
    print('After deleting one occurrence, singleton levels 0 through 100 all satisfy the climb rule')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    test_small_exceptions()
    for q,p in ((2,2),(3,3),(4,2)):
        plane(q,p)
    two_copies()
