"""Exact checks for the two contraction obstructions and the regular case."""
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise SystemExit("Run with assertions enabled")


def graph(m, extra):
    # H is 0,1. Add j paths 1 -> w -> 0 and a tail at w=2.
    j = m + extra
    y = j + 2
    edges = [(0, 1)] * m
    for w in range(2, y):
        edges.extend([(1, w), (w, 0)])
    for z in range(y + 1, y + 2 * m):
        edges.extend([(2, z), (z, y)])
    return y + 2 * m, edges


def check_cuts(m, n, edges):
    neighbors = [[] for _ in range(n)]
    for u, v in edges:
        neighbors[u].append(1 << v)
        neighbors[v].append(1 << u)
    inner = [0] * (1 << n)
    degree = [0] * (1 << n)
    minimum = len(edges) + 1
    for mask in range(1, 1 << n):
        bit = mask & -mask
        old = mask ^ bit
        nbr = neighbors[bit.bit_length() - 1]
        inner[mask] = inner[old] + sum(bool(z & old) for z in nbr)
        degree[mask] = degree[old] + len(nbr)
        assert inner[mask] <= m * (mask.bit_count() - 1)
        cut = degree[mask] - 2 * inner[mask]
        if cut % 2:
            minimum = min(minimum, cut)
    assert minimum == 2 * m - 1 and inner[3] == m
    return degree[3] - 2 * inner[3]


def boundary(n, edges, values):
    assert len(values) == len(edges)
    net = [F(0)] * n
    for (u, v), f in zip(edges, values, strict=True):
        net[u] += f
        net[v] -= f
    return net


def witness(m, extra, n, edges, r):
    j, top = m + extra, r - 1
    # Tail uses m unit paths and m-1 reverse paths of value m/(m-1).
    tail = [F(1)] * (2 * m) + [-F(m, m - 1)] * (2 * (m - 1))
    outer = [top] * (2 * j) + tail
    net = boundary(n, edges[m:], outer)
    assert net[:2] == [-j * top, j * top] and not any(net[2:])
    assert all(1 <= abs(v) <= top for v in outer)
    # A modular completion, recorded in units r*h on H.
    h = (j * top - r) / m
    assert 1 <= h <= top
    residue = [h] * m + [f % r for f in outer]
    assert all(1 <= v <= top for v in residue)
    assert all(v % r == 0 for v in boundary(n, edges, residue))
    assert not any(sum(h - r * b for b in bits) == j * top
                   for bits in product([0, 1], repeat=m))
    # Changing exactly the first outer path gives a true circulation.
    adjusted = [h] * m + [-F(1)] * 2 + outer[2:]
    assert all((v - w) % r == 0 for v, w in zip(adjusted, residue, strict=True))
    assert not any(boundary(n, edges, adjusted))
    if extra:
        assert j * top > m * top
    else:
        assert not any(boundary(n, edges, [top] * m + outer))


def regular(m):
    # Alternating bundles around a 2m-cycle. Check the integral grid after
    # scaling by m-1. A bundle's rounded total depends only on its sum.
    p, q = 2 * m, m - 1
    values = [s * x for s in [-1, 1] for x in range(q, p - q + 1)]
    demands = {0}
    for _ in range(m - 1):
        demands = {a + b for a in demands for b in values}
    count = 0
    for b in demands:
        for total in range(m * q, m * (p - q) + 1):
            k, rem = divmod(total - b, p)
            if rem == 0:
                assert 0 <= k <= m
                count += 1
    return count


if __name__ == "__main__":
    masks = 0
    for m in range(2, 6):
        for extra in (0, 1):
            n, edges = graph(m, extra)
            assert check_cuts(m, n, edges) == 2 * (m + extra)
            masks += (1 << n) - 1
            for t in (F(m), F(2 * m - 1, 2) + F(1, n + 1)):
                witness(m, extra, n, edges, 2 * t / (t - 1))
        print(f"m={m}: D={2*m} blocks fixed residues, D={2*m+2} blocks every fixed-value lift")
    print(masks, "nonempty vertex sets checked, both parameters tested on all eight graphs")
    print(sum(regular(m) for m in range(2, 33)), "regular bundle checks through m=32")
