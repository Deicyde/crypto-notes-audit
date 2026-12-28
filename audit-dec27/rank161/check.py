"""Check small full matrices over F_2 against both orientations of the formula."""
from itertools import product, chain
from math import prod


def action(b, x, c):
    if not b:
        return x
    digit = c % 2
    d = action(b-1, x//2, c//2)
    if d is None or digit > x % 2:
        return None
    return 2*d + (x % 2 - digit)


def rank(rows):
    basis = {}
    for v in rows:
        while v:
            i = v.bit_length() - 1
            if i not in basis:
                basis[i] = v
                break
            v ^= basis[i]
    return len(basis)


def below(c, v):
    return all(a & b == a for a, b in zip(c, v))


def ideals(codes):
    # Enumerate all downward-closed sets, including the empty one.
    def visit(i, present):
        if i == len(codes):
            yield present
            return
        c = codes[i]
        yield from visit(i+1, present)
        if all(a in present for a in codes[:i] if below(a, c)):
            yield from visit(i+1, present+[c])
    yield from visit(0, [])


def matrices(q, A, B):
    M, N = sorted((A, B))
    b, high = M.bit_length()-1, N.bit_length()-1
    codes = list(product(range(M), repeat=q))
    xterms = list(product(range(A), repeat=q))
    yterms = list(product(range(B), repeat=q))
    rows, keep = {}, {}
    for c in codes:
        by_exp = {}
        for i, x in enumerate(xterms):
            # The higher derivative masks in the Lean-sized box are zero.
            u = tuple(action(high, a, d) for a, d in zip(x, c))
            assert u == tuple(action(b, a, d) for a, d in zip(x, c))
            if None in u:
                continue
            for j, y in enumerate(yterms):
                exponent = tuple(z+t for z, t in zip(u, y))
                bit = i*len(yterms)+j
                by_exp[exponent] = by_exp.get(exponent, 0) ^ (1 << bit)
        rows[c] = list(by_exp.values())
        keep[c] = [v for exp, v in by_exp.items()
                   if all(d < min(M, e+d+1, M+N-1-e-d) for e, d in zip(exp, c))]
    count = 0
    for subset in ideals(codes):
        count += 1
        expected = sum(prod(M+N-1-2*d for d in c) for c in subset)
        pivots = list(chain.from_iterable(keep[c] for c in subset))
        assert len(pivots) == rank(pivots) == expected
        assert rank(chain.from_iterable(rows[c] for c in subset)) == expected
    print(f"q={q} widths={A},{B} families={count} full-rank={(A*B)**q}")
    if q == 2 and M == 4:
        subset = [c for c in codes if all((c[0] & c[1]) >> i & 1 == 0 for i in range(b))]
        live = sum(map(lambda c: len(rows[c]), subset))
        print(f"  order one per digit, nonzero rows={live}, rank={rank(chain.from_iterable(rows[c] for c in subset))}")
    return count


if __name__ == "__main__":
    assert __debug__
    sizes = [(1, 2, 2), (1, 4, 8), (2, 2, 4), (2, 4, 4), (2, 4, 8), (3, 2, 4), (4, 2, 2)]
    total = sum(matrices(q, A, B) for q, M, N in sizes for A, B in sorted({(M, N), (N, M)}))
    print("Total rank and basis comparisons", total)
