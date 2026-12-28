"""Match open faces. Test all immediate face inclusions for continuity."""
from itertools import combinations, product
from fractions import Fraction as Q
from profiles import faces, profile, subdivide


def normalize(K, h):
    v, e = profile(K)[:2]
    for r, start in [(5, 6*v-e), (4, e-5*v)]:
        assert start <= h
        for _ in range(h-start):
            K = subdivide(K, r)
    return K


def check(X, Y, h):
    # On each relative interior, take the affine rule pairing the kth
    # vertex with the kth vertex of the corresponding face.
    pairs = {s: t for r in range(1, 6)
             for s, t in zip(sorted(faces(X, r)), sorted(faces(Y, r)), strict=True)}
    inv = {t: s for s, t in pairs.items()}
    assert len(inv) == len(pairs) == 72*h+62
    assert all(inv[t] == s for s, t in pairs.items())
    edges = [0]*6
    conflicts = [0]*6
    for s, t in pairs.items():
        r = len(s)
        assert len(t) == r
        if r <= 1:
            continue
        for sub in combinations(s, r-1):
            # Use distinct positive coefficients. The limit differs exactly
            # when the two affine assignments disagree on at least one vertex.
            weight = [Q(2*i, r*(r-1)) for i in range(1, r)]
            assert sum(weight) == 1
            restricted = tuple(t[s.index(v)] for v in sub)
            left = dict(zip(restricted, weight))
            right = dict(zip(pairs[sub], weight))
            assert (left == right) == (restricted == pairs[sub])
            edges[r] += 1
            conflicts[r] += left != right
    assert sum(conflicts) and conflicts[5]
    print(f"{len(pairs)} open pieces, {sum(conflicts)}/{sum(edges)} incompatible "
          f"inclusions, {conflicts[5]}/{edges[5]} at tetrahedra inside facets")


if __name__ == "__main__":
    assert __debug__
    for h in [21, 27]:
        X = normalize(set(combinations(range(6), 5)), h)
        Y = normalize(set(product(*(range(i, i+2) for i in range(0, 10, 2)))), h)
        print(f"h={h}, simplex boundary to cross-polytope boundary, then inverse")
        check(X, Y, h)
        check(Y, X, h)
