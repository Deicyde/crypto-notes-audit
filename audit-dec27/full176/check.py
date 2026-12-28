"""Small connected port systems. Numbers are actual input positions, including repeats."""
from collections import Counter, defaultdict
from itertools import product
from math import prod


def parity(mask):
    return mask.bit_count() & 1


def row(edges, addresses, R):
    m = 0
    for e, a in zip(edges, addresses, strict=True):
        m ^= 1 << (e*R + a)
    return m


def census(name, v, edges, R, extra):
    n = len(edges)
    loops = [e for e, (a, b) in enumerate(edges) if a == b]
    crossing = [e for e in range(n) if e not in loops]
    r = len(crossing)
    ports = [[i for i, edge in enumerate(edges) for a in edge if a == u] for u in range(v)]
    near = [[e for e in ps if e not in loops] for ps in ports]
    # Permute the numbering by putting all RHS=0 positions before RHS=1.
    universe = [(u, a, b) for b in range(2) for u in range(v)
                for a in product(range(R), repeat=len(ports[u]))]
    assert 0 <= extra < len(universe)
    positions = universe + universe[:extra]
    groups = [[i for i, (u, a, b) in enumerate(positions) if u == j] for j in range(v)]
    sizes = Counter(positions)
    M = [row(ports[u], a, R) for u, a, b in positions]
    tables = range(2 ** (n*R))
    all_tables = (1 << len(tables)) - 1
    ok = [0] * len(positions)
    full = Counter()
    restrict = {}
    extensions = defaultdict(set)
    crossrows = [(u, a) for u in range(v) for a in product(range(R), repeat=len(near[u]))]
    for y in tables:
        p = 0
        for i, (_, _, b) in enumerate(positions):
            if parity(M[i] & y) == b:
                ok[i] |= 1 << y
                p |= 1 << i
        # A witness for maximality at every omitted position.
        for i, (u, a, b) in enumerate(positions):
            if not (p >> i) & 1:
                assert (p >> universe.index((u, a, 1-b))) & 1
        full[p] += 1
        sig = tuple(parity(y & row(near[u], a, R)) for u, a in crossrows)
        cm = tuple((y >> (e*R + a) ^ y >> (e*R)) & 1 for e in loops for a in range(1, R))
        assert restrict.setdefault(p, (sig, cm)) == (sig, cm)
        extensions[sig].add(p)
    assert len(set(restrict.values())) == len(full) == 2**(n*(R-1)+v-1)
    assert set(full.values()) == {2**(n-v+1)}
    assert len(extensions) == 2**(r*(R-1)+v-1)
    assert {len(c) for c in extensions.values()} == {2**(len(loops)*(R-1))}

    def solutions(chosen):
        good = all_tables
        for i in chosen:
            good &= ok[i]
        return good

    positive = defaultdict(list)
    candidates = 0
    for choice in product(*groups):
        candidates += 1
        address = defaultdict(set)
        rhs = []
        for i in choice:
            u, a, b = positions[i]
            rhs.append(b)
            for e, t in zip(ports[u], a, strict=True):
                address[e].add(t)
        contradictory = not solutions(choice)
        assert contradictory == (all(len(s) == 1 for s in address.values()) and sum(rhs) % 2 == 1)
        if not contradictory:
            continue
        assert all(solutions(choice[:i] + choice[i+1:]) for i in range(v))
        signature = (tuple(next(iter(address[e])) for e in crossing), tuple(rhs))
        positive[signature].append(choice)
    assert len(positive) == R**r * 2**(v-1)
    for (a, rhs), choices in positive.items():
        total = 0
        for b in product(range(R), repeat=len(loops)):
            ad = dict(zip(crossing + loops, a + b))
            total += prod(sizes[u, tuple(ad[e] for e in ports[u]), rhs[u]] for u in range(v))
        assert len(choices) == total

    # Every pair of distinct signatures on either side has disjoint
    # violation sets against some common choice on the opposite side.
    def violations(x, y):
        a, b = x
        ad = dict(zip(crossing, a))
        return sum(1 << u for u in range(v)
                   if b[u] != y[crossrows.index((u, tuple(ad[e] for e in near[u])))])
    matrix = [[violations(x, y) for y in extensions] for x in positive]
    def disjoint(A):
        for i, r1 in enumerate(A):
            for r2 in A[:i]:
                assert any((a & b) == 0 for a, b in zip(r1, r2, strict=True))
    disjoint(matrix)
    disjoint(list(zip(*matrix, strict=True)))
    for x, choices in positive.items():
        for choice in choices:
            for p, (sig, _) in restrict.items():
                absent = sum(1 << u for u, i in enumerate(choice) if not (p >> i) & 1)
                assert absent == violations(x, sig) != 0
    print(f"{name} R={R}, bits={len(positions)} ({extra} repeated), one-per-vertex selections={candidates}, "
          f"minimal one-per-vertex positives={sum(map(len,positive.values()))} over {len(positive)} signatures, "
          f"maximal negatives={len(full)} over {len(extensions)} signatures, "
          f"completions per negative={2**(len(loops)*(R-1))}")


def rectangles(d, R):
    # For every partial assignment of RHS bits to local address tuples,
    # use ALL columns opposite to every assigned RHS.
    tuples = list(product(range(R), repeat=d))
    m = len(tuples)
    T = 2**(R*d)
    both = (1 << T) - 1
    vals = [sum(1 << y for y in range(T) if parity(row(range(d), a, R) & y)) for a in tuples]
    tight = 0
    for signs in product((-1, 0, 1), repeat=m):
        k = 0
        allowed = both
        for b, test in zip(signs, vals, strict=True):
            if b >= 0:
                k += 1
                allowed &= test if b == 0 else both ^ test
        mass = k * allowed.bit_count()
        assert 2*mass <= T
        tight += 2*mass == T
    assert tight >= 2*m
    print(f"local degree {d}, R={R}: {3**m} signed subsets, {tight} attain coverage 1/{2*m}")


def margulis(a):
    # All port-address rows for one-bit addresses, in the upstream eight-port order.
    R = 2
    def rank(rows):
        basis = {}
        for x in rows:
            while x:
                i = x.bit_length()
                if i not in basis:
                    basis[i] = x
                    break
                x ^= basis[i]
        return len(basis)
    C, F, loops = [], [], 0
    for x, y in product(range(a), repeat=2):
        tails = [(x-2*y, y), (x-2*y-1, y), (x, y-2*x), (x, y-2*x-1)]
        ps = [(g*a + (i % a))*a + (j % a) for g in range(4) for i, j in [(x, y), tails[g]]]
        cs = [e for e in ps if ps.count(e) == 1]
        loops += (8-len(cs))//2
        for ports, space in ((ps, F),(cs, C)):
            space.extend(row(ports, ad, R) for ad in product(range(R), repeat=len(ports)))
    v, n = a*a, 4*a*a
    assert loops == 4*a
    rF, rC = rank(F), rank(C)
    assert (rF, rC) == (n*(R-1)+v-1, (n-loops)*(R-1)+v-1)
    print(f"Margulis a={a}, R={R}: {len(F)} port rows, ranks full/crossing={rF}/{rC}, "
          f"completions per negative=2^{rF-rC}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    census("single edge", 2, [(0,1)], 4, 0)
    census("parallel edges", 2, [(0,1),(0,1),(1,1)], 2, 7)
    census("two loops at one vertex", 2, [(0,1),(0,0),(0,0)], 2, 0)
    census("triangle and two loops", 3, [(0,1),(1,2),(2,0),(0,0),(2,2)], 2, 13)
    for d, R in ((1,2),(1,4),(2,2),(3,2)):
        rectangles(d,R)
    for a in (2,3,4,7):
        margulis(a)
