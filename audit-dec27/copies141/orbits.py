"""Enumerate signed-column orbits for cyclic subgroups and compare ranks."""
from itertools import product, permutations
from math import lcm


def rank(rows, p):
    pivots = {}
    for row in rows:
        row = [c % p for c in row]
        for i, c in enumerate(row):
            if c == 0:
                continue
            if i in pivots:
                for j, v in enumerate(pivots[i]):
                    row[j] = (row[j] - c*v) % p
            else:
                pivots[i] = [(v*pow(c, -1, p)) % p for v in row]
                break
    return len(pivots)


def trial(n, k, gen):
    # A signature has one coordinate per base positive assignment. Each
    # orbit of codes gives a count vector. Negative copies use the same
    # count matrix, applied to a separate set of coordinates.
    def support(x):
        return sum(1 << v for v in {u for u, w in zip(x[::2], x[1::2]) if u != w})
    eligible = [i for i in range(1 << n) if i.bit_count() <= k]
    seen, columns = set(), set()
    for code in product(range(n), repeat=2*k):
        if code in seen:
            continue
        x, count = code, [0]*(1 << n)
        while x not in seen:
            seen.add(x)
            count[support(x)] += 1
            x = tuple(gen[i] for i in x)
        assert x == code
        columns.add(tuple(count[i] for i in eligible))
    # For the one-element domain the base positive weights are all 1.
    # The negative values are their negatives. Duplicate orbit signatures
    # do not change the span.
    rows = [list(r) for r in zip(*columns)]
    lengths = []
    for i in range(n):
        j, d = gen[i], 1
        while j != i:
            d, j = d+1, gen[j]
        lengths.append(d)
    order = lcm(*lengths)
    results = []
    for p in (2, 3, 5, 7):
        # A name is fixed by a Sylow p-subgroup of this cyclic group
        # exactly if the length of its cycle is prime to p.
        fixed = sum(d % p != 0 for d in lengths)
        expectation = order % p != 0 or (k < p and fixed >= 2)
        success = rank(rows, p) == rank([r+[1] for r in rows], p)
        assert success == expectation, (n, k, gen, p, fixed)
        results.append(success)
    return results


for n in range(2, 6):
    # One permutation per cycle type.
    reps = {}
    for g in permutations(range(n)):
        todo = set(range(n))
        shape = []
        while todo:
            i, d = todo.pop(), 1
            while g[i] in todo:
                i = g[i]
                todo.remove(i)
                d += 1
            shape.append(d)
        reps[tuple(sorted(shape))] = g
    counts = [0, 0, 0, 0]
    for k in range(1, 4):
        for shape, g in sorted(reps.items()):
            flags = trial(n, k, g)
            counts = [a+int(b) for a, b in zip(counts, flags)]
            if n == 5 and shape == (1, 1, 3):
                print(f'5 names, one 3-cycle, k={k}, invariant solution mod 3: {flags[1]}')
    print(f'{n} names, {3*len(reps)} (cycle type, level) pairs per prime, feasible mod 2,3,5,7: {counts}')
