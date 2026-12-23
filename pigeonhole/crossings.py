"""Check the crossing identities in Crossings.md, using exact binary arithmetic."""
from collections import defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations
from math import comb

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def ones(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask -= b


def rank(rows):
    basis = {}
    for x in rows:
        while x:
            k = x.bit_length()-1
            if k not in basis:
                basis[k] = x
                break
            x ^= basis[k]
    return len(basis)


def weight(n):
    sizes = [n//4+(i < n%4) for i in range(4)]
    return sum(a*b*c for a,b,c in combinations(sizes,3))


def budget(m,n):
    return max((m-2)*weight(n), (n-2)*weight(m), ((m-1)**2//4)*((n-1)**2//4))


def signatures(n):
    """Return attainable determinant vectors for unrestricted, one-anchor and
    two-anchor arguments, all indexed by triples in lexicographic order."""
    triples = list(combinations(range(n),3))
    free, anchored, pair = set(), set(), set()
    for x,y in combinations_with_replacement(range(1<<n),2):
        s = sum((len({((x>>j)&1,(y>>j)&1) for j in tri}) == 3) << k
                for k,tri in enumerate(triples))
        free.add(s)
        if x.bit_count() == 1 or y.bit_count() == 1:
            anchored.add(s)
        if x.bit_count() == y.bit_count() == 1:
            pair.add(s)
    assert [max(map(int.bit_count, xs)) for xs in (free,anchored,pair)] == [
        weight(n), (n-1)**2//4, n-2]
    # Restrict to triples containing index 0 and make the diagonal zero.
    ranks = {}
    for s in free | {(1<<len(triples))-1}:
        rows = [0]*n
        for k in ones(s):
            pivot,i,j = triples[k]
            if not pivot:
                rows[i] |= 1<<j
                rows[j] |= 1<<i
        ranks[s] = rank(rows)
    assert max(ranks[s] for s in free) == 2
    assert ranks[(1<<len(triples))-1] == 2*((n-1)//2)
    return free, anchored, pair


def allowed(m,n):
    A,B = signatures(m), signatures(n)
    s = set()
    for r in range(3):
        for x in A[r]:
            for y in B[2-r]:
                s.add(sum(y << (i*comb(n,3)) for i in ones(x)))
    assert max(map(int.bit_count,s)) == budget(m,n)
    return s


def disk(m,n):
    """Parity of independent crossings for all pairs of triples simultaneously.
    Each set of cells on an incident half-edge is encoded as an integer."""
    masks = {}
    for k,R in enumerate(combinations(range(m),3)):
        for h,C in enumerate(combinations(range(n),3)):
            cells = [i*n+j for i in R for j in C]
            bit = 1 << (k*comb(n,3)+h)
            for a,b in combinations(cells,2):
                if a//n != b//n and a%n != b%n:
                    masks[a,b] = masks.get((a,b),0) | bit

    @cache
    def before(X,Y):
        ans = 0
        for a in ones(X):
            for b in ones(Y):
                ans ^= masks.get((a,b),0)
        return ans

    def evaluate(sequence):
        parity, boundary = 0, 0
        for S in sequence:
            boundary ^= S
        assert boundary == 0
        for X,Y in combinations(sequence,2):
            parity ^= before(X,Y)
        return parity
    return evaluate


def exhaustive(m,n):
    signatures_ok = allowed(m,n)
    evaluate = disk(m,n)
    cells = [[i*n+j for j in range(n)] for i in range(m)] + [
        [i*n+j for i in range(m)] for j in range(n)]
    stars = [sum(1<<x for x in s) for s in cells]
    # A support occurring under several center choices has identical geometry.
    labels = sorted({sum(1<<x for x in subset) for s in cells
                     for k in range(1,len(s)//2+1) for subset in combinations(s,k)})
    rectangles = [(1<<0)|(1<<j)|(1<<(i*n))|(1<<(i*n+j)) for i in range(1,m) for j in range(1,n)]
    synd = {s: sum(((s&r).bit_count()%2)<<k for k,r in enumerate(rectangles)) for s in labels}
    pairs = defaultdict(list)
    for X,Y in combinations_with_replacement(labels,2):
        pairs[synd[X]^synd[Y]].append((X,Y))
    # Up to four of the stars can be active. Build the unique small expansion.
    star_sum = {}
    for k in range(5):
        for subset in combinations(stars,k):
            mask = 0
            for x in subset:
                mask ^= x
            assert mask not in star_sum
            star_sum[mask] = subset
    cases = orders = 0
    found = set()
    for group in pairs.values():
        for A,B in group:
            for C,D in group:
                if B>C:
                    continue
                expansion = star_sum[A^B^C^D]
                stubs = (A,B,C,D)+expansion
                cases += 1
                # Fix the first stub and identify reflected orders.
                for tail in permutations(range(1,len(stubs))):
                    if tail[0] > tail[-1]:
                        continue
                    seq = (A,)+tuple(stubs[i] for i in tail)
                    s = evaluate(seq)
                    assert s in signatures_ok
                    found.add(s)
                    orders += 1
    print(f"{m}x{n}: {cases} support quadruples, {orders} orders up to rotation and reflection, "
          f"{len(found)} signatures, all factored, maximum weight {max(map(int.bit_count,found))}/{comb(m,3)*comb(n,3)}")


def grid(m,n):
    # Raw (unnormalized) west-to-south paths on a square grid of side m.
    evaluate = disk(m,n)
    total, active = 0, 0
    for i in range(m):
        for j in range(m):
            north = sum(1<<(k*n+j) for k in range(i)) if j < n else 0
            south = sum(1<<(k*n+j) for k in range(i+1)) if j < n and i < m-1 else 0
            east = sum(1<<(i*n+k) for k in range(j+1,n))
            west = sum(1<<(i*n+k) for k in range(j,n)) if j else 0
            row = sum(1<<(i*n+k) for k in range(n)) if j == 0 else 0
            col = sum(1<<(k*n+j) for k in range(m)) if j < n and i==m-1 else 0
            parity = evaluate((north,east,south,west,row,col))
            total ^= parity
            active += parity != 0
    assert total == (1<<(comb(m,3)*comb(n,3)))-1
    print(f"{m}x{n} grid routes: {active} contributing disks, parity odd on all {total.bit_count()} triple pairs")


def lower(m,n):
    numerator = comb(m,3)*comb(n,3)
    bound = budget(m,n)
    print(f"{m}x{n}: rank lower bound {((m-1)//2)*((n-1)//2)}, "
          f"triple count lower bound {(numerator+bound-1)//bound}")


if __name__ == '__main__':
    exhaustive(5,5)
    exhaustive(6,5)
    grid(8,5)
    grid(9,6)
    for dims in ((8,5),(9,6),(103,100),(1000003,1000000),(10003,100)):
        lower(*dims)
