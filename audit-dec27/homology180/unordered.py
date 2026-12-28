"""Note 180: the multiset of minima forgets the binary vector space structure.

Run python3 -I -B unordered.py with Python 3.10+.  Two explicit simple graphs,
no graph search.  A present edge has weight 2 and an absent edge weight 1 on
the complete graph. The lattices are the integral flows on that graph.
"""
from collections import Counter
from itertools import combinations

if not __debug__:
    raise RuntimeError("assertions must be enabled")

N = 7
EDGES = tuple(combinations(range(N), 2))
INDEX = {e: k for k, e in enumerate(EDGES)}
COMMON = {(0, 1), (0, 2), (0, 4), (1, 3), (1, 4), (2, 3), (2, 5)}
G = COMMON | {(4, 6)}
H = COMMON | {(3, 6)}


def degree_two(g):
    neighbors = [set() for _ in range(N)]
    for a, b in g:
        neighbors[a].add(b)
        neighbors[b].add(a)
    v, = (i for i in range(N) if len(neighbors[i]) == 2)
    return v, tuple(sorted(neighbors[v])) in g


def cuts(g):
    # N odd: the smaller side is unique, including the empty side.
    counts = Counter()
    for k in range(N//2 + 1):
        for side in combinations(range(N), k):
            crossing = sum((i in side) != (j in side) for i, j in g)
            counts[k, crossing] += 1
    assert sum(counts.values()) == 2**(N-1)
    return counts


def cut_histogram(counts, edge_count):
    # Averaging (-1)^|support intersect cut| over cuts projects onto
    # even-degree supports. Expand each product of 1 +/- t^weight exactly.
    answer = [0] * (len(EDGES) + edge_count + 1)
    for (k, cross2), multiplicity in counts.items():
        cross1 = k*(N-k) - cross2
        poly = [1]
        for weight, total, crossed in ((1, len(EDGES)-edge_count, cross1),
                                       (2, edge_count, cross2)):
            assert 0 <= crossed <= total
            for j in range(total):
                sign = -1 if j < crossed else 1
                old = poly
                poly = old + [0]*weight
                for i, v in enumerate(old):
                    poly[i+weight] += sign*v
        for i, v in enumerate(poly):
            answer[i] += multiplicity*v
    divisor = 2**(N-1)
    assert all(v >= 0 and v % divisor == 0 for v in answer)
    return [v//divisor for v in answer]


def basis():
    # Orient edges from smaller to larger. Each chord outside the star at
    # N-1 occurs in just its own vector, with coefficient 1. The remaining
    # flow after subtracting chord coefficients lives on a tree, hence is 0.
    out = []
    for i, j in combinations(range(N-1), 2):
        v = [0] * len(EDGES)
        v[INDEX[i, j]] = v[INDEX[j, N-1]] = 1
        v[INDEX[i, N-1]] = -1
        out.append(v)
    return out


def determinant(vectors, g):
    # Bareiss elimination on the integral Gram matrix. Positive definiteness
    # ensures nonzero leading principal minors. No floating-point rounding.
    weights = [1 + (e in g) for e in EDGES]
    a = [[sum(w*x*y for w, x, y in zip(weights, u, v))
          for v in vectors] for u in vectors]
    prev = 1
    for k in range(len(a)-1):
        pivot = a[k][k]
        assert pivot > 0
        for i in range(k+1, len(a)):
            for j in range(k+1, len(a)):
                num = pivot*a[i][j] - a[i][k]*a[k][j]
                a[i][j], rem = divmod(num, prev)
                assert rem == 0
        prev = pivot
    return a[-1][-1]


def direct_histograms(vectors):
    # Reduce the integral basis mod 2. Two integral flows of the same
    # parity differ by twice an integral flow, by division coordinatewise.
    supports = [0]
    for v in vectors:
        tri = sum(1 << i for i, x in enumerate(v) if x)
        supports += [s ^ tri for s in supports]
    assert len(set(supports)) == len(supports) == 2**(len(EDGES)-N+1)
    incident = [sum(1 << i for i, e in enumerate(EDGES) if a in e)
                for a in range(N)]
    masks = [sum(1 << INDEX[e] for e in g) for g in (G, H)]
    tables = [[0]*(len(EDGES)+len(g)+1) for g in (G, H)]
    for s in supports:
        # Orient one closed trail at a time. A unit circulation on exactly
        # these edges attains the coordinatewise lower bound for both graphs.
        remaining = s
        balance = [0]*N
        while remaining:
            start = EDGES[(remaining & -remaining).bit_length()-1][0]
            a = start
            while (choices := remaining & incident[a]):
                bit = choices & -choices
                i, j = EDGES[bit.bit_length()-1]
                b = i+j-a
                balance[a] += 1
                balance[b] -= 1
                remaining ^= bit
                a = b
            assert a == start
        assert balance == [0]*N
        for mask, table in zip(masks, tables):
            table[s.bit_count() + (s & mask).bit_count()] += 1
    return tables


def main():
    assert G <= set(EDGES) and H <= set(EDGES) and len(G) == len(H) == 8
    assert degree_two(G) == (3, False) and degree_two(H) == (4, True)
    print("Common edges: 01 02 04 13 14 23 25. G adds 46. H adds 36.")
    print("Unique degree-two vertex: G 3 off all triangles, H 4 on a triangle.")
    counts = cuts(G)
    assert counts == cuts(H)
    for k in range(N//2 + 1):
        row = sorted((c, v) for (i, c), v in counts.items() if i == k)
        print(f"cut side {k}, (crossing graph edges, multiplicity): {row}")
    expected = cut_histogram(counts, len(G))
    vectors = basis()
    first, second = direct_histograms(vectors)
    assert first == second == expected
    assert sum(expected) == 2**len(vectors)
    print(f"Common histogram by minimum 0..{len(expected)-1}: {expected}")
    print(f"Cosets per graph: {sum(expected)}. Cut and direct counts agree.")
    dets = tuple(determinant(vectors, g) for g in (G, H))
    assert dets == (1139260, 1139084)
    print(f"Rank {len(vectors)} integral Gram determinants (G, H): {dets}")


if __name__ == "__main__":
    main()
