"""Finite checks accompanying the general arguments. Only the standard library is needed."""

from functools import lru_cache
from hashlib import sha256
from itertools import product
from pathlib import Path


def excerpts():
    content = Path(__file__).with_name("Machines.lean").read_bytes()
    expected = (
        "137aadb8a263c4a147af74907009b5975984e50aee341d24a202841697124f2e",
        "5382c1e5284699b91a47a4a159dee1b2904d8c26712a08f60994930b229a9054",
    )
    blocks = content.split(b"-- Begin CC0 excerpt,")[1:]
    assert len(blocks) == len(expected)
    for block, ref in zip(blocks, expected):
        data = block.split(b"\n", 1)[1].split(b"-- End excerpt.")[0]
        assert sha256(data).hexdigest() == ref
        print("Definitions.lean excerpt matches pinned SHA-256", ref)


def rank(h):
    # GF(2) elimination on the nonempty-intersection matrix, low column first.
    pivots = {}
    for s in range(1, 1 << h):
        row = sum(1 << (t - 1) for t in range(1, 1 << h) if s & t)
        while row:
            key = row & -row
            if key not in pivots:
                pivots[key] = row
                break
            row ^= pivots[key]
    assert len(pivots) == (1 << h) - 1
    return len(pivots)



def binary(h):
    # Test the actual odd cut and the two-step unambiguous construction.
    full = (1 << h) - 1
    subsets = range(1, full+1)

    def swap(s):
        return (s & ~3) | ((s & 1) << 1) | ((s & 2) >> 1)

    def rotate(s):
        return ((s << 1) & full) | (s >> (h-1))

    def g(s):
        return swap((s >> 1) | ((s & 1) << (h-1)))

    def move(s, b, c):
        if b == 0:
            return swap(s) if c == 0 else rotate(s)
        return (s | ((s & 1) << 1)) if c == 0 else (s & ~1)

    isolated = {s for s in subsets if s & 1 and s & g(1) and not s & 2}
    t = 1 << max(0, h-3)
    assert len(isolated) == t
    pairs = {(0, s): (s, 0) for s in subsets}
    pairs.update({(1, s): (0, s) for s in subsets})
    for u in isolated:
        v = rotate(swap(u))
        assert g(v) == u
        pairs[0, u] = pairs[1, v] = (u, v)
    assert len(set(pairs.values())) == 2*full - t
    pivots = {}
    for s, b in product(subsets, range(2)):
        dest = [move(s, b, c) for c in range(2)]
        choices = {pairs[c, u] for c, u in enumerate(dest) if u}
        for c, u in enumerate(dest):
            assert [q[c] for q in choices if q[c]] == ([u] if u else [])
        # Odd-cut matrix with the tests D_S, b | c, D_T.
        row = sum(1 << (c*full + j-1) for c in range(2) for j in subsets if dest[c] & j)
        while row:
            key = row & -row
            if key not in pivots:
                pivots[key] = row
                break
            row ^= pivots[key]
    assert len(pivots) == 2*full - t
    print("h=%d isolated=%d odd rank=%d total=%d, all two-step choices verified" %
          (h, t, len(pivots), full+len(pivots)))


def check_systems(p):
    # Store a linear relation as its set of (left-vector, right-vector) pairs.
    @lru_cache(None)
    def vectors(d):
        return tuple(product(range(p), repeat=d))

    @lru_cache(None)
    def flats(d):
        # Close the zero subspace under adjoining a generator.
        zero = frozenset({(0,) * d})
        seen, stack = {zero}, [zero]
        while stack:
            plane = stack.pop()
            for v in vectors(d):
                if v not in plane:
                    larger = frozenset(
                        tuple((x + k*y) % p for x, y in zip(u, v))
                        for u in plane for k in range(p)
                    )
                    if larger not in seen:
                        seen.add(larger)
                        stack.append(larger)
        return seen

    @lru_cache(None)
    def rels(a, b):
        return frozenset(frozenset((z[:a], z[a:]) for z in S) for S in flats(a+b))

    @lru_cache(None)
    def dot(x, y):
        assert len(x) == len(y)
        return sum(a*b for a, b in zip(x, y)) % p

    @lru_cache(None)
    def dual(R):
        x, y = next(iter(R))
        return frozenset(
            (f, g) for f in vectors(len(x)) for g in vectors(len(y))
            if all(dot(f, u) == dot(g, v) for u, v in R)
        )

    def comp(A, B):
        return frozenset((x, z) for x, y in A for t, z in B if y == t)

    assert len(rels(2, 2)) == {2: 67, 3: 212}[p]
    tested = 0
    for a in (1, 2):
        for c in (0, 2):
            for A, B in product(rels(a, 2), rels(2, c)):
                C = comp(A, B)
                assert C in rels(a, c)
                assert dual(C) == comp(dual(A), dual(B))
                if (a, c) == (1, 0):
                    assert (((1,), ()) in C) != (((1,), ()) in dual(C))
                tested += 1
    print("GF(%d) middle dimension 2, all %d composable pairs for ends (1 or 2, 0 or 2)" % (p, tested))


if __name__ == "__main__":
    excerpts()
    print("GF(2) intersection ranks for h=2 through 9", [rank(h) for h in range(2, 10)])
    for h in range(2, 10):
        binary(h)
    for p in (2, 3):
        check_systems(p)
