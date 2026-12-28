"""Finite checks for Theorem 1.4's geometric loop model. Standard library only."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product

T, U, V = 15, 16, 32
K = tuple(range(1, T + U + V))      # Nonempty proper faces of the 5-simplex
A = set(range(1, T))                # Nonempty proper faces of the tetrahedron
D = tuple(s for s in K if s not in A)
B = (T, U, V, T | U, U | V, V | T)


def sub(s, t):
    return (s & t) == s


def retract(s):
    return sum(a for a in (T, U, V) if sub(a, s))


def chains(faces, prefix=()):
    for s in faces:
        if not prefix or (prefix[-1] != s and sub(prefix[-1], s)):
            c = prefix + (s,)
            yield c
            yield from chains(faces, c)


def counts(flags):
    by_dim = Counter(map(len, flags))
    return tuple(by_dim[d] for d in range(1, max(by_dim) + 1))


def rank2(columns):
    pivots = {}
    for c in columns:
        while c:
            i = c.bit_length()
            if i not in pivots:
                pivots[i] = c
                break
            c ^= pivots[i]
    return len(pivots)


def betti1(flags):
    edges = {f: i for i, f in enumerate(f for f in flags if len(f) == 2)}
    r1 = rank2((1 << s) | (1 << t) for s, t in edges)
    r2 = rank2(sum(1 << edges[e] for e in combinations(f, 2))
               for f in flags if len(f) == 3)
    return len(edges) - r1 - r2


def meridian(s, t):
    a, b = retract(s), retract(t)
    return int((a, b) == (T, T | U)) - int((a, b) == (T | U, T))


def complement():
    all_flags = list(chains(K))
    outside = list(chains(D))
    target = list(chains(B))
    naive = list(chains((U, V, U | V)))
    for f in all_flags:
        tail = tuple(s for s in f if s not in A)
        assert bool(tail) == (f[-1] not in A)
        assert f[len(f)-len(tail):] == tail
        if tail:
            assert all(any(sub(tail[0], s) and not sub(bit, a) and sub(bit, tail[0])
                           for bit in (1, 2, 4, 8, 16, 32))
                       for s in tail for a in A)
    for f in outside:
        image = tuple(map(retract, f))
        assert all(t in B and sub(t, s) for s, t in zip(f, image))
        assert all(retract(t) == t for t in image)
        for i in range(len(f)):
            prism = image[:i+1] + f[i:]
            assert all(sub(s, t) for s, t in zip(prism, prism[1:]))
        if len(f) == 3:
            s, t, u = f
            assert meridian(s, t) + meridian(t, u) == meridian(s, u)
    walk = (T, T | U, U, U | V, V, T | V, T)
    assert all(sub(s, t) or sub(t, s) for s, t in zip(walk, walk[1:]))
    assert sum(map(meridian, walk, walk[1:])) == 1
    assert [betti1(c) for c in (naive, outside, target)] == [0, 1, 1]
    print("All ambient flags", counts(all_flags))
    for name, c in (("Subdivision of naive vertex deletion", naive),
                    ("Correct complement", outside), ("Retract", target)):
        print(name, counts(c), "mod-two first Betti number", betti1(c))
    print("All ordered prisms checked, triangle cocycle sums zero, six-edge loop value one")


def charts():
    checks = 0
    for s in sorted(A):
        pos = [i for i in range(4) if s & (1 << i)]
        zero = [i for i in range(4) if i not in pos]
        center = Q(1, len(pos))
        for coords in product(range(-2, 3), repeat=4):
            v = [Q(x, 128) for x in coords]
            x = [Q(0)]*6
            for i, a in zip(pos[1:] + zero[1:], v[:2]):
                x[i] = a + (center if i in pos else 0)
            low = min(x[i] for i in zero)
            x[4], x[5] = low + v[2], low + v[3]
            shift = min(x[i] for i in zero + [4, 5])
            for i in zero + [4, 5]:
                x[i] -= shift
            x[pos[0]] = 1 - sum(x)
            assert all(x[i] > 0 for i in pos) and min(x) == 0 and sum(x) == 1
            mask = sum(1 << i for i, p in enumerate(x) if p)
            assert mask in K and (mask in A) == (v[2:] == [0, 0])
            tangents = [x[i]-center for i in pos[1:]] + [x[i]-x[zero[0]] for i in zero[1:]]
            assert tangents + [x[i]-min(x[j] for j in zero) for i in [4, 5]] == v
            checks += 1
    print("Chart round trips and knot membership at", checks, "points over", len(A), "face centers")


if __name__ == "__main__":
    complement()
    charts()
