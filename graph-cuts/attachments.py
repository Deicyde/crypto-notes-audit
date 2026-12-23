"""Exact finite checks for the two conventions for attaching edges in Note 185."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import comb

K = 5610
G = F(1, 2**63)
A = F(22, 512)
U = K * (K // 2 + 1)


def prefix(x):
    return (1 << x.bit_count()) - 1


def loads(xs, width):
    return tuple(sum(x >> j & 1 for x in xs) for j in range(width))


def energy(xs, width):
    return sum(v*v for v in loads(xs, width))


def check_nested():
    checked = zero = 0
    for xs in combinations_with_replacement(range(16), 5):
        delta = energy(list(map(prefix, xs)), 4) - energy(xs, 4)
        formula = sum(min(x.bit_count(), y.bit_count()) - (x & y).bit_count()
                      for x in xs for y in xs)
        nested = all(x & y in (x, y) for x in xs for y in xs)
        assert formula == delta >= 0 and (delta == 0) == nested
        checked += 1
        zero += nested
    print(f"4 slots, 5 incidence sets: {checked} multisets, {zero} nested, {checked-zero} strict")


def check_moment():
    for n in range(4, 17, 2):
        adj = dis = 0
        for t in combinations(range(n), n//2):
            x = [(i in t) for i in range(4)]
            adj += (x[0] != x[1]) and (x[0] != x[2])
            dis += (x[0] != x[1]) and (x[2] != x[3])
        count = comb(n, n//2)
        assert F(adj, count) == F(n, 4*(n-1))
        assert F(dis, count) == F(n*(n-2), 4*(n-1)*(n-3))
        assert F(adj-dis, count) == -F(n, 4*(n-1)*(n-3))
    print("Adjacent/disjoint edge probabilities verified for all balanced sets, n=4,6,...,16")


def check_law(sat):
    # Two labels, the uniform ordered pair law, and two choices of right side.
    rows = [(i, j, i ^ j if sat else 1) for i, j in product(range(2), repeat=2)]
    outcomes = []
    for x in product(range(2), repeat=2):
        mu = F(sum((-1)**t for t in x), 2)
        assert sum((-1)**(x[i]+x[j]) - mu**2 for i, j, _ in rows) == 0
        outcomes.append((sum(x) == 1, F(sum(x[i] ^ x[j] ^ r for i,j,r in rows), 4)))
    if sat:
        assert any(balanced and cost <= A for balanced, cost in outcomes)
    else:
        assert all(cost >= A + G for _, cost in outcomes)
    aux = [(i, j, l) for i, j, r in rows for l in range(3) if l % 2 != r]
    B = K*K*len(rows)
    result = []
    for lean in [False, True]:
        clique_loads = []
        for u in range(2):
            supports = [(i == u) + 2*(j == u) for i, j, _ in aux]
            if lean:
                supports = list(map(prefix, supports))
            clique_loads.append(loads(supports, 2))
        # All other contributions to the degree sum of squares are identical.
        square_sum = sum((B - 1 + d)**2 for ds in clique_loads for d in ds)
        # All bisections avoiding clique splits, with anchor 0 fixed to side 0.
        spectrum = Counter()
        for x in [(0,1), (1,0)]:
            for vals in product(range(2), repeat=len(aux)):
                cost = 0
                for bit, (i, j, l) in zip(vals, aux):
                    for u in range(2):
                        s = (i == u) + 2*(j == u)
                        z = prefix(s) if lean else s
                        cost += (x[u] != bit) * z.bit_count()
                    cost += l if bit else 2-l
                spectrum[cost] += comb(len(aux), sum(vals))
        result.append((square_sum, spectrum, clique_loads[0]))
    assert result[0][1] == result[1][1] and max(result[0][1]) < B - 1
    delta = result[1][0] - result[0][0]
    assert delta > 0
    print(f"Encodes({sat}): left label loads {result[0][2]} -> {result[1][2]}, "
          f"sum degree^2 change +{delta}, unsplit spectrum {sorted(result[0][1].items())}")


def check_complement():
    # Coordinates 0..7 are independent linear functions, coordinate 8 the constant.
    # For each p, use the same injective tuple of offsets in the two blocks.
    counts = [Counter() for _ in range(512)]
    for p in range(512):
        row = [p ^ a ^ c for a in (0, 256) for c in range(1,256)]
        assert len(set(row)) == 510 and set(row).isdisjoint({p, p ^ 256})
        for i, u in enumerate(row):
            counts[u][i] += 1
    assert all(len(z) == 510 and set(z.values()) == {1} for z in counts)
    d = 256
    delta = sum((sum(z.values()) * d)**2 - sum((e*d)**2 for e in z.values()) for z in counts)
    assert delta == 512*510*509*d*d
    print(f"Complement orbit: 512 rows, no repeats or original labels, energy change +{delta}")
    # The fixed pair of uniform shifted labels, even after independent offsets.
    for shift, offset0, offset1 in product(range(8), repeat=3):
        left = Counter(p ^ offset0 for p in range(8))
        right = Counter(p ^ shift ^ offset1 for p in range(8))
        assert left == right
    print("Paired marginals: all 512 combinations of shift and two offsets over F2^3 agree")


def check_core(m, d, lean):
    # Dimension-reduced graph after removing all auxiliary vertices.
    b = d+1
    parts = [list(range(i*b,(i+1)*b)) for i in range(m)]
    parts += [list(range(i*m*b,(i+1)*m*b)) for i in (1,2)]
    n = 3*m*b
    graph = [set() for _ in range(n)]
    def edge(x,y):
        assert x != y and y not in graph[x]
        graph[x].add(y)
        graph[y].add(x)
    for part in parts:
        for x,y in combinations(part,2):
            edge(x,y)
    for var in parts[:m]:
        for anchor in parts[m:]:
            for i in range(d):
                edge(var[0 if lean else i],anchor[i])
    def connected(gone):
        gone = set(gone)
        start = next(i for i in range(n) if i not in gone)
        seen = gone | {start}
        queue = [start]
        while queue:
            for x in graph[queue.pop()]:
                if x not in seen:
                    seen.add(x)
                    queue.append(x)
        return len(seen) == n
    target = 1 if lean else d
    checks = 0
    for k in range(target):
        for gone in combinations(range(n), k):
            assert connected(gone)
            checks += 1
    assert not connected(parts[0][:target])
    cuts = []
    for bits in product(range(2), repeat=m+2):
        s = {x for i,part in enumerate(parts) if bits[i] for x in part}
        cuts.append(sum(len(graph[x] - s) for x in s))
    return cuts, checks


def check_bounds():
    assert U < 2**24 < K*K-1
    assert (1 + F(1,2**89))*2**24 < K*K - 1
    assert (1 + F(1,2**93))*(2*K*K + 2**24) < 3*K*K
    assert F(9,16)*(2**110 - 1) > 3*K*K
    margins = []
    for n in (510,1020,5610):
        for a in (0,1):
            z = sum(n-i for i in range(n+1) if i%2 != a)
            c = z + F(n*(n-1),8) - F(a,2)
            assert c == F(3*n*n-n,8) + a*F(n-1,2)
            margins.append(2*c - n*(n//2+1))
    assert min(margins) > 5
    assert K*K - U > 4
    print(f"k={K}, per-row upper bound {U}, k^2={K*K}, minimum 2c - n(n/2+1)={min(margins)}")
    print(f"Printed core connectivity >= {2*K*K}, formal core connectivity = 1")


if __name__ == "__main__":
    check_nested()
    check_moment()
    check_law(True)
    check_law(False)
    check_complement()
    for m,d in [(2,2),(2,3),(4,3),(2,4)]:
        paper, n0 = check_core(m,d,False)
        formal, n1 = check_core(m,d,True)
        assert paper == formal
        print(f"Scaled core m={m}, D={d}: connectivity {d} vs 1, {n0+n1} smaller deletion sets, "
              f"all {len(paper)} whole-clique cuts agree")
    check_bounds()
