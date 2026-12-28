"""Exact checks for Note 214. Python 3.10 or later, standard library only."""
from itertools import combinations, permutations, product


def balanced(t):
    return tuple((t+i)//3 for i in range(3))


def graph_reps(n):
    # Exhaust the orbits, keeping only connected simple graphs.
    edges = list(combinations(range(n), 2))
    bits = {e: 1 << i for i, e in enumerate(edges)}
    maps = [[bits[tuple(sorted((p[u], p[v])))] for u, v in edges]
            for p in permutations(range(n))]
    seen = set()
    for mask in range(1 << len(edges)):
        if mask in seen:
            continue
        indices = [i for i in range(len(edges)) if (mask >> i) & 1]
        orbit = {sum(m[i] for i in indices) for m in maps}
        assert not seen.intersection(orbit)
        seen.update(orbit)
        g = [edges[i] for i in indices]
        reach = {0}
        for _ in range(n):
            for u, v in g:
                if u in reach or v in reach:
                    reach.update((u, v))
        if len(reach) == n:
            yield g
    assert len(seen) == 1 << len(edges)


def graph_count():
    graphs = sets = path = cycle = short = 0
    for n in range(3, 7):
        for g in graph_reps(n):
            graphs += 1
            m = len(g)
            all_edges = (1 << m)-1
            nb = [sum(1 << j for j, f in enumerate(g) if e != f and set(e) & set(f))
                  for e in g]
            assert all(nb)
            single = sum(1 << i for i, a in enumerate(nb) if a.bit_count() == 1)
            can_be_pair = sum(1 << i for i, a in enumerate(nb) if a.bit_count() <= 2)
            neighbors = [0]
            for x in nb:
                neighbors += [x | y for y in neighbors]
            for J in range(1, all_edges+1):
                sets += 1
                N = neighbors[J]
                deficit = J.bit_count() - N.bit_count()
                slack = (J & single).bit_count() - 2*deficit
                assert slack >= 0
                matching = 2*J.bit_count() == n and not (J & N)
                assert (deficit > 0) == (matching and m == n-1)
                short += deficit > 0
                if J == all_edges:
                    assert (slack == 0) == (single == 0)
                else:
                    assert (slack == 0) == (matching and (J & can_be_pair) == J)
                    if slack == 0:
                        assert m in (n-1, n)
                        path += m == n-1
                        cycle += m == n
    print("connected representatives", graphs, "nonempty row sets", sets,
          "proper tight path", path, "cycle", cycle, "ordinary deficits", short)


def concentration():
    # The only inequalities used in the concentration proof, including unequal masses.
    n = 0
    for t, s in product(range(1, 65), repeat=2):
        dots = [sum(a*b for a, b in zip(balanced(t), perm))
                for perm in permutations(balanced(s))]
        assert max(dots) == (t*s+2)//3 and min(dots) == t*s//3
        n += 1
    masks = 0
    for mask in range(512):
        # Candidate positions whose sums are in a two-value target.
        a = [[(mask >> (3*i+j)) & 1 for j in range(3)] for i in range(3)]
        if any(all(r) for r in a + list(zip(*a))):
            continue
        if any(sum(x*y for x, y in zip(r, s)) >= 2 for r, s in combinations(a, 2)):
            continue
        assert any(all(not a[i][p[i]] for i in range(3)) for p in permutations(range(3)))
        masks += 1
    print("pairs of masses", n, "two-target patterns passing the structural tests", masks)


def trees(p):
    for edges in combinations(combinations(range(p), 2), p-1):
        seen = {0}
        for _ in range(p):
            for u, v in edges:
                if u in seen or v in seen:
                    seen.update((u, v))
        if len(seen) == p:
            yield edges


def bound(p):
    return 3 * 2**(p-1) * (2**p // 3)


def count(p, external, offset, lists):
    # Direct evaluation of vertex sums. The matched edge at i is {2i, 2i+1}.
    match = [(2*i, 2*i+1) for i in range(p)]
    outer = good = 0
    for f in product(*lists[p:]):
        total = list(offset)
        for (u, v), y in zip(external, f):
            total[u] += y
            total[v] += y
        if any(total[u] == total[v] for u, v in match):
            continue
        outer += 1
        # Matching values shift both ends equally. Compare every other edge now.
        ways = sum(all(total[u] + m[u//2] != total[v] + m[v//2] for u, v in external)
                   for m in product(*lists[:p]))
        assert ways >= 3 * 2**(p-1)
        good += ways
    assert outer >= 2**p // 3 and good >= bound(p)
    return outer, good


def all_lifts():
    for p in range(2, 5):
        lifts = trials = sharp = 0
        for tree in trees(p):
            for sides in product(range(4), repeat=p-1):
                external = [(2*u+t//2, 2*v+t%2) for (u, v), t in zip(tree, sides)]
                lifts += 1
                for k in range(3):
                    a = [0]*(2*p)
                    lists = [(0, 1, 2)]*(2*p-1)
                    if k == 1:
                        a = [0 if i % 2 == 0 else 1 for i in range(2*p)]
                        lists = [(-1, 0, 1)]*(2*p-1)
                    if k == 2:
                        a = [(lifts+3*i*i) % 5-2 for i in range(2*p)]
                        lists = [(-2-i%2, i%2, 2+(i+lifts)%3) for i in range(2*p-1)]
                    _, good = count(p, external, a, lists)
                    trials += 1
                    sharp += good == bound(p)
        assert lifts == p**(p-2)*4**(p-1)
        print("pairs", p, "labelled lifts", lifts, "tests", trials, "equality", sharp)


def paths():
    for p in range(2, 8):
        # Enumerate every weighting of the original path, all edges in path order.
        last = int(p % 2 == 0)
        good = 0
        for y in product(range(3), repeat=2*p-1):
            s = [y[0]] + [a+b for a, b in zip(y, y[1:])] + [last+y[-1]]
            good += all(a != b for a, b in zip(s, s[1:]))
        assert good == bound(p)
        print("path vertices", 2*p, "tested", 3**(2*p-1), "valid", good)


if __name__ == "__main__":
    graph_count()
    concentration()
    all_lifts()
    paths()
