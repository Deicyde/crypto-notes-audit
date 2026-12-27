"""Finite controls for Note 215, Theorem 1.1 and its electrical proof.

Run with python3 -B limits.py. All arithmetic is exact. A graph has three
vertices a,b,c and edge multiplicities in the order ab, ac, bc. Bundles
compress orientations by their forward counts, preserving out-degrees and
reachability. Small cases also get a separate labeled-edge enumeration.
These checks do not establish unbounded theorems or recheck upstream Lean.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod

if not __debug__:
    raise SystemExit("Run without -O so that assertions are active.")

PAIRS = ((0, 1), (0, 2), (1, 2))
PARTITIONS = ((0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 1, 2))


def labeled_edges(sizes):
    return tuple(e for e, n in zip(PAIRS, sizes) for _ in range(n))


def strength(edges):
    return min(F(sum(p[u] != p[v] for u, v in edges), len(set(p)) - 1)
               for p in PARTITIONS)


def oriented(sizes, counts):
    # An arc is present precisely when at least one copy uses it.
    degrees, reach = [0] * 3, [{i} for i in range(3)]
    for (u, v), n, fwd in zip(PAIRS, sizes, counts):
        assert 0 <= fwd <= n
        degrees[u] += fwd
        degrees[v] += n - fwd
        if fwd:
            reach[u].add(v)
        if fwd < n:
            reach[v].add(u)
    for k in range(3):
        for row in reach:
            if k in row:
                row.update(reach[k])
    return tuple(degrees), all(len(row) == 3 for row in reach)


def orientations(sizes):
    result = Counter()
    for counts in product(*(range(n + 1) for n in sizes)):
        multiplicity = prod(comb(n, j) for n, j in zip(sizes, counts))
        result[oriented(sizes, counts)] += multiplicity
    assert result.total() == 2 ** sum(sizes)
    return result


def individual(edges):
    # On three vertices a proper nonempty cut has a singleton side.
    # Check each directed cut explicitly, independently of reachability.
    result = Counter()
    for bits in product((0, 1), repeat=len(edges)):
        arcs = [e if b else e[::-1] for e, b in zip(edges, bits)]
        degrees = tuple(sum(u == i for u, v in arcs) for i in range(3))
        strong = all(any(p[u] == j and p[v] != j for u, v in arcs)
                     for p in PARTITIONS[:3] for j in range(2))
        result[degrees, strong] += 1
    return result


def residues(degrees, m):
    return tuple(x % m for x in degrees)


def prescriptions(hist, m, length):
    compatible = {(a, b, (length - a - b) % m)
                  for a, b in product(range(m), repeat=2)}
    feasible = {residues(d, m) for d, _ in hist}
    strong = {residues(d, m) for d, good in hist if good}
    assert strong <= feasible <= compatible
    return compatible, feasible, strong


def check_network(edges, trees, weights):
    # Sum products over labeled spanning trees, then separately compute
    # shares by grounding c and inverting the 2-by-2 Laplacian.
    assert len(weights) == len(edges) and min(weights) > 0
    masses = [F(0)] * len(edges)
    total = F(0)
    for i, j in trees:
        w = weights[i] * weights[j]
        total += w
        masses[i] += w
        masses[j] += w
    s, u, v = (sum(w for edge, w in zip(edges, weights) if edge == pair)
               for pair in PAIRS)
    det = (s + u) * (s + v) - s * s
    assert det == total > 0
    resistance = dict(zip(PAIRS, ((u + v) / det, (s + v) / det, (s + u) / det)))
    shares = [w * resistance[e] for e, w in zip(edges, weights)]
    assert shares == [mass / total for mass in masses]
    assert sum(shares) == 2
    cut = sum(q for e, q in zip(edges, shares) if 2 in e)
    assert cut == 1 + u * v / det > 1
    return shares, cut - 1


def family(m):
    sizes = m, 1, m - 1
    edges = labeled_edges(sizes)
    assert strength(edges) == m
    # On three vertices, two edges form a tree iff they meet all vertices.
    trees = {(i, j) for i, j in combinations(range(len(edges)), 2)
             if len(set(edges[i] + edges[j])) == 3}
    assert len(trees) == m * m + m - 1
    packing = [(i, i + m) for i in range(m)]
    assert set(packing) <= trees
    assert sorted(i for pair in packing for i in pair) == list(range(2*m))
    # Uniform on this packing realizes 1/m on every edge, assigning zero
    # weight to all other trees, including every double crossing of c.
    loads = Counter(i for pair in packing for i in pair)
    target = F(1, m)
    assert all(F(loads[i], m) == target for i in range(2*m))
    hist = orientations(sizes)
    if m <= 7:
        assert hist == individual(edges)
    compatible, feasible, strong = prescriptions(hist, m, len(edges))
    assert compatible == feasible
    assert strong == {alpha for alpha in compatible if alpha[2] != 0}
    assert (0, 0, 0) in feasible - strong and (0, 1, m-1) in strong
    for a, b, c in compatible:
        # Orient ac from c to a. When c != 0 the forward arcs include
        # a directed triangle. When c == 0 all edges incident to c leave.
        counts = ((a or m), 0, m - c) if c else (a, 0, 0)
        degrees, good = oriented(sizes, counts)
        assert residues(degrees, m) == (a, b, c) and good == (c != 0)
    # One nonuniform rational choice and a sequence approaching a singular
    # Laplacian. For the latter, all ab weights are 1, all others are t.
    check_network(edges, trees, [F(i+2, i+3) for i in range(2*m)])
    previous = F(1)
    for t in (F(1), F(1, 2), F(1, 10), F(1, 100), F(1, 10000)):
        shares, excess = check_network(edges, trees, [F(1)] * m + [t] * m)
        den = m*m + (m-1)*t
        assert shares == ([m / den] * m + [(m + (m-1)*t) / den]
                          + [(m+t) / den] * (m-1))
        assert excess == (m-1)*t / den > 0
        error = max(abs(q - target) for q in shares)
        assert max(shares) > target and 0 < error < previous
        previous = error
    return len(feasible), len(strong), len(trees), excess


def other_graphs():
    # Include disconnected graphs and moduli larger than the strength.
    checked = ordinary = universal_strong = below = 0
    for sizes in product(range(5), repeat=3):
        edges = labeled_edges(sizes)
        hist, tau = orientations(sizes), strength(edges)
        for m in range(1, 6):
            compatible, feasible, strong = prescriptions(hist, m, len(edges))
            assert tau < m or compatible == feasible
            assert (tau > m) == (compatible == strong)
            checked += 1
            ordinary += compatible == feasible
            universal_strong += compatible == strong
            below += tau < m and compatible == feasible
    print(f"125 labeled multiplicity triples x 5 moduli = {checked} cases")
    print(f"All prescriptions feasible in {ordinary}, including {below} with tau < m")
    print(f"All prescriptions strongly feasible in {universal_strong}, exactly tau > m")


if __name__ == "__main__":
    print("Three vertices with m ab edges, one ac and m-1 bc")
    print("m  tau   feasible   strong   trees   excess on cut c at t=1/10000")
    for m in range(2, 33):
        feasible, strong, trees, excess = family(m)
        print(f"{m:2}  {m:3}   {feasible:8}   {strong:6}   {trees:5}   {excess}")
    print("Matched individual labeled orientations for m=2 through 7")
    print("Checked 6 positive networks per m by two exact methods")
    other_graphs()
    print("PASS. Finite checks only.")
