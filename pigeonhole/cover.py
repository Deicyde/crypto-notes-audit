"""Finite checks of the sharper planar obstruction. Python 3.10+, no dependencies."""
from collections import defaultdict, Counter
from itertools import combinations, combinations_with_replacement
from math import comb

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def bitindices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask -= bit


def fixed_pair(m, n):
    """Enumerate every four nonempty labels whose XOR is in the star span.
    Labels are distinguished by their centers even on singleton supports.
    """
    assert m >= n >= 5
    rows = [[r*n+c for c in range(n)] for r in range(m)]
    cols = [[r*n+c for r in range(m)] for c in range(n)]
    labels = [(i, sum(1 << t for t in subset))
              for i, cells in enumerate(rows+cols)
              for k in range(1, len(cells)//2+1)
              for subset in combinations(cells, k)]
    # Quotient by all row and column stars. A matrix is in their span iff
    # the XOR on every rectangle through the upper left corner vanishes.
    rectangles = [(1 << 0) | (1 << j) | (1 << (i*n)) | (1 << (i*n+j))
                  for i in range(1,m) for j in range(1,n)]
    codes = [sum(((mask & rect).bit_count() % 2) << j for j, rect in enumerate(rectangles))
             for _, mask in labels]
    pairs = defaultdict(list)
    for i,j in combinations_with_replacement(range(len(labels)),2):
        pairs[codes[i]^codes[j]].append((i,j))
    checked = 0
    counts = Counter()
    for group in pairs.values():
        for i,j in group:
            for k,l in group:
                if j > k:
                    continue
                checked += 1
                centers = Counter()
                union = 0
                for a in (i,j,k,l):
                    centers[labels[a][0]] += 1
                    union |= labels[a][1]
                required = None
                for s,t in combinations(bitindices(union),2):
                    r,c = divmod(s,n)
                    u,v = divmod(t,n)
                    if r != u and c != v:
                        endpoints = {r,u,m+c,m+v}
                        required = endpoints if required is None else required & endpoints
                if required is None:
                    continue
                counts[len(centers)] += 1
                if len(centers) == 2:
                    charge = set(centers)
                elif len(centers) == 3:
                    charge = {u for u in centers if centers[u] == 1}
                else:
                    assert len(centers) == 4
                    assert set(centers) <= required
                    charge = {u for u in centers if u < m}
                assert len(charge) == 2 and charge <= required
    print(f"{m}x{n}: {len(labels)} labels, {checked} admissible quadruples, "
          f"all disjoint witnesses charge a fixed pair, counts by centers {dict(sorted(counts.items()))}")


def cover(n):
    """Independent search over all labeled graphs up through the minimum size."""
    reds = list(combinations(range(n),3))
    blues = list(combinations(range(n, 2*n),3))
    tests = [set(a+b) for a in reds for b in blues]
    edges = [sum((i in t and j in t) << k for k,t in enumerate(tests))
             for i,j in combinations(range(2*n),2)]
    all_tests = (1 << len(tests))-1
    examined = 0
    for size in range((n-1)**2//4+1):
        count = 0
        for subset in combinations(edges,size):
            examined += 1
            union = 0
            for t in subset:
                union |= t
            count += union == all_tests
        if count:
            assert size == (n-1)**2//4
            print(f"n={n}: {examined} labeled graphs, minimum {size} pairs, {count} optimal covers")
            return
    raise AssertionError("The balanced construction was not found")


def parts(n, limit):
    if n == 0:
        yield ()
    for a in range(min(n,limit),0,-1):
        for rest in parts(n-a,a):
            yield (a,)+rest


def inequalities(max_n):
    checked = 0
    for n in range(3,max_n+1):
        target = (n-1)**2//4
        assert comb(n//2,2)+comb(n-n//2,2) == target
        data = [(sum(t[:2]), t[0], sum(comb(i,2) for i in t), len(t)) for t in parts(n,n)]
        for x,y in combinations_with_replacement(data,2):
            checked += 1
            (A,u,xx,a),(B,w,yy,b) = sorted((x,y), reverse=True)
            if min(a,b) <= 2:
                assert xx+yy >= target
            else:
                # The proof's three alternative lower bounds for the cross-edge
                # count, multiplied by 6. Class sizes here are integers.
                for mult in (2*n,3*(n-u),6*(n-A)):
                    bound = 6*(xx+yy)+(n-B)*mult
                    assert (bound+5)//6 >= target
    print(f"n=3..{max_n}: all {checked} unordered pairs of class-size partitions pass")


if __name__ == '__main__':
    fixed_pair(5,5)
    fixed_pair(6,5)
    for n in (3,4,5):
        cover(n)
    inequalities(20)
