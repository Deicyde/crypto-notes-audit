"""Exact prime-field checks for the optimal coefficient of Lemma 5.2."""
from fractions import Fraction as Fr
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O.")


def rank(vectors, q):
    """Incrementally reduce sparse vectors with hashable coordinate indices."""
    pivots = {}
    for v in vectors:
        v = {a: z % q for a, z in v.items() if z % q}
        while v:
            i = min(v)
            c = v[i]
            if i not in pivots:
                inv = pow(c, -1, q)
                pivots[i] = {a: z * inv % q for a, z in v.items()}
                break
            for a, z in pivots[i].items():
                w = (v.get(a, 0) - c * z) % q
                if w:
                    v[a] = w
                else:
                    v.pop(a, None)
    return len(pivots)


def vectors(coeffs, b, d):
    # Each column lists (row, exponent tuple) -> coefficient.
    # Its translates form the coefficient matrix of vector multiplication.
    for column in coeffs:
        for powers in product(range(b), repeat=d):
            yield {(row, tuple(u + v for u, v in zip(idx, powers))): z
                   for (row, idx), z in column.items()}


def evaluate(column, point, q):
    out = {}
    for (row, idx), c in column.items():
        for v, e in zip(point, idx):
            c *= pow(v, e, q)
        out[row] = (out.get(row, 0) + c) % q
    return out


def vanish(roots, q):
    v = [1]
    for a in roots:
        v = [(x - a * y) % q for x, y in zip([0]+v, v+[0])]
    return v


def extremal(q, b, delta, d, scalar):
    if scalar:
        seed = [[vanish(range(delta), q)]]
    else:
        m = b + delta
        assert m <= q
        seed = []
        for col in range(m):
            f = vanish(((col + j) % m for j in range(delta)), q)
            seed.append([[(z * pow(col, i, q)) % q for z in f] for i in range(b)])
    for factors in product(seed, repeat=d):
        column = {}
        for row in product(range(len(seed[0])), repeat=d):
            for index in product(range(delta + 1), repeat=d):
                c = 1
                for factor, i, e in zip(factors, row, index):
                    c = (c * factor[i][e]) % q
                if c:
                    column[row, index] = c
        yield column


def cases():
    for q, b, delta, d in [(3, 2, 1, 2), (5, 2, 2, 2), (5, 4, 1, 2),
                            (7, 4, 1, 2), (7, 6, 2, 2), (5, 4, 2, 3),
                            (17, 8, 1, 1), (3, 2, 1, 3)]:
        for scalar in (False, True):
            if (scalar and b + delta < q) or (not scalar and b + delta > q):
                continue
            coeffs = list(extremal(q, b, delta, d, scalar))
            image = rank(vectors(coeffs, b, d), q)
            n = len(coeffs)
            assert image == n*b**d  # kernel, value and jet images are zero
            r = sum(rank((evaluate(c, x, q) for c in coeffs), q)
                    for x in product(range(q), repeat=d))
            rho = Fr(r, q**d)
            best = max(Fr(b+delta, b), Fr(q, q-delta))**d
            assert n == best*rho
            print("scalar" if scalar else "matrix", f"Q={q} B={b} degree={delta} d={d}",
                  f"columns={n} image={image}/{n*b**d} rho={rho} optimal={best}")


def general():
    # All two-entry rows of bivariate multiaffine polynomials over F_2.
    for raw in product(range(2), repeat=8):
        columns = [{(0, ex): c for ex, c in zip(product(range(2), repeat=2), raw[4*j:])}
                   for j in range(2)]
        rho = Fr(sum(rank((evaluate(c, x, 2) for c in columns), 2)
                     for x in product(range(2), repeat=2)), 4)
        ratios = [Fr(rank(vectors(columns, b, 2), 2), b*b) for b in range(1, 6)]
        assert ratios == sorted(ratios, reverse=True)
        assert ratios[0] <= 4*rho
    print("All 256 binary bivariate two-entry rows passed at cutoffs 1 through 5.")


if __name__ == "__main__":
    cases()
    general()
