"""Integer checks for Note 180, Hardness/{Matrix,Graphs,Reduction}.lean.

Run python3 -I -B matrix.py with Python 3.10+.  The samples are graphMatrix
of the path on m true vertices and the path on m-1 with one padding index.
These checks concern the lattice calculation only.
"""
from itertools import product

if not __debug__:
    raise RuntimeError("assertions must be enabled")


def path(m, true):
    return tuple(8 if i == j < true else
                 7 if max(i, j) < true and abs(i - j) == 1 else 6
                 for i in range(m) for j in range(m))


def lift(s, lines, n):
    # Pair active entries in order along each row, then each column.
    # In the resulting graph an entry has at most one neighbor of each
    # kind. Cycles alternate kinds, so each component admits opposite signs.
    links = [[] for _ in range(n)]
    for line in lines:
        active = [i for i in line if s >> i & 1]
        for i, j in zip(active[::2], active[1::2]):
            links[i].append(j)
            links[j].append(i)
    x = [0] * n
    for start in range(n):
        if x[start] or not (s >> start & 1):
            continue
        x[start] = 1
        stack = [start]
        while stack:
            i = stack.pop()
            for j in links[i]:
                if not x[j]:
                    x[j] = -x[i]
                    stack.append(j)
                assert x[j] == -x[i]
    return x


def necks(x, m):
    # Signed neck measurements on the two families of spheres.
    return ([sum(x[i*m:(i+1)*m]) for i in range(m)] +
            [-sum(x[j::m]) for j in range(m)])


def exhaustive_gram(m, d, minima):
    # An independent check for the unpadded case using the Gram entries
    # directly and every signed support. This search is over ternary lifts.
    n = m*m
    pairs = [(i, j, 2 * ((i//m == j//m) + 2*(i%m == j%m)))
             for i in range(n) for j in range(i)
             if i//m == j//m or i%m == j%m]
    best = {}
    for x in product((-1, 0, 1), repeat=n):
        s = sum(1 << i for i, v in enumerate(x) if v)
        q = sum((w+3)*v*v for w, v in zip(d, x))
        q += sum(c*x[i]*x[j] for i, j, c in pairs)
        best[s] = min(q, best.get(s, q))
    assert len(best) == len(minima)
    assert all(best[s] == f for s, f in enumerate(minima))


def walsh(values):
    # Unnormalized Walsh transform over the binary coordinate space.
    out = list(values)
    b = 1
    while b < len(out):
        for base in range(0, len(out), 2*b):
            for i in range(base, base+b):
                a, c = out[i], out[i+b]
                out[i], out[i+b] = a+c, a-c
        b *= 2
    return out


def spectrum(minima, weights):
    size = len(minima)
    transformed = walsh(minima)
    assert 2*transformed[0] == size * sum(weights.values())
    assert all(2*transformed[k] == -size * weights.get(k, 0)
               for k in range(1, size))
    return {k: -2*v // size for k, v in enumerate(transformed) if k and v}


def check(m):
    n = m*m
    size = 1 << n
    lines = ([range(i*m, (i+1)*m) for i in range(m)] +
             [range(j, n, m) for j in range(m)])
    masks = [sum(1 << i for i in line) for line in lines]
    costs = [1]*m + [2]*m
    samples = (path(m, m), path(m, m-1))
    tables = [[], []]
    for s in range(size):
        x = lift(s, lines, n)
        z = necks(x, m)
        assert all(v*v == (s >> i & 1) for i, v in enumerate(x))
        assert all(abs(v) == ((s & mask).bit_count() & 1)
                   for v, mask in zip(z, masks))
        # Every integer lift has the same measurement parities. Each square
        # is at least that parity, so simultaneous equality certifies a minimum.
        qneck = sum(w*v*v for w, v in zip(costs, z))
        lower = sum(w for w, mask in zip(costs, masks)
                    if (s & mask).bit_count() & 1)
        for d, table in zip(samples, tables):
            value = qneck + sum(w*v*v for w, v in zip(d, x))
            assert value == lower + sum(w for i, w in enumerate(d) if s >> i & 1)
            table.append(value)

    if m <= 3:
        exhaustive_gram(m, samples[0], tables[0])

    for d, table in zip(samples, tables):
        assert all(6 <= w <= 8 for w in d)
        weights = {1 << i: w for i, w in enumerate(d)}
        weights.update(zip(masks, costs))
        assert len(weights) == n+2*m and 0 not in weights
        assert spectrum(table, weights) == weights

        # Also check the spectrum after a binary change of basis on inputs.
        # S -> S xor (S >> 1) pulls characters back by the transposed map.
        dual = {k ^ ((k << 1) & (size-1)): w for k, w in weights.items()}
        assert len(dual) == len(weights)
        assert spectrum([table[s ^ (s >> 1)] for s in range(size)], dual) == dual

    print(f"m={m} balanced supports={size} path/padded min tables={len(tables)} "
          f"nonconstant frequencies per table={n+2*m} "
          f"ternary Gram search (path)={3**n if m <= 3 else 'skipped'}")


if __name__ == "__main__":
    for side in (2, 3, 4):
        check(side)
    print("PASS: parity minima and all integer Walsh coefficients, original and sheared bases")
