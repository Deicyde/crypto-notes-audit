"""Exact checks for equal word outputs but different repeated-read extensions."""
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O or -OO. Unset PYTHONOPTIMIZE.")


def weight(m, target, source):
    """Numerator over 4n for one position, or 4m for a whole color."""
    return 1 + 3*m*(target == source)


def leaf(m, j, k, side, path):
    a, b, c = path
    if a == b == c:
        return (a+j-k) % m
    return (j+side) % m


def row(m, color, side, symbol):
    # Ascending coefficients of w + (1-mw) * [symbol is exceptional].
    hit = int((color+side) % m == symbol)
    return hit, 1-m*hit


def triple(first, second, third):
    a, b = first
    c, d = second
    e, f = third
    return a*c*e, a*c*f + (a*d+b*c)*e, (a*d+b*c)*f + b*d*e, b*d*f


def zero_mod_cubic(m, coefficients):
    # Reduce by w^3 = 3w - 2/m. The three tests clear denominators.
    a, b, c, d = coefficients
    assert m*a == 2*d and b == -3*d and c == 0


def symbolic(m):
    # The cubic m*w^3 - 3*m*w + 2 decreases strictly on [0,1/m].
    hi = Q(1, m)
    assert 3*m*(hi**2-1) < 0 and m*hi**3 - 3*m*hi + 2 < 0
    zero_mod_cubic(m, (2, -3*m, 0, m))  # 3t - 1 + (1-t)^3/m^2
    colors = range(m)
    paths = tuple(product(colors, repeat=3))
    for side in (0, 1):
        # Every row is constant within its color. The three answers are
        # drawn independently from that row at the SAME sampled position.
        masses = []
        for k in colors:
            p = [row(m, k, side, a) for a in colors]
            assert tuple(map(sum, zip(*p))) == (1, 0)
            masses.append([triple(p[a], p[b], p[c]) for a, b, c in paths])
        for j in colors:
            out = [[0]*4 for _ in colors]
            for k in colors:
                prob = weight(m, j, k)
                for path, coeff in zip(paths, masses[k]):
                    cell = out[leaf(m, j, k, side, path)]
                    for i in range(4):
                        cell[i] += prob*coeff[i]
            for a, cell in enumerate(out):
                e, slope = row(m, j, side, a)
                # This output identity holds before imposing the cubic.
                assert cell == [4*m*e, 0, 0, 4*m*slope]
                # Multiply 3P - 2D - T(P) by 4m. Each D entry is 1/m.
                zero_mod_cubic(m, (12*m*e-8-cell[0], 12*m*slope-cell[1],
                                    -cell[2], -cell[3]))
    return 2*m**5, 2*m*m


def deterministic(m, n):
    """All words, targets and sampled positions for the selected sizes."""
    assert n % m == 0
    kernels = []
    for j in range(m):
        for k in range(m):
            a = [(y, y, y) for y in range(m)]
            values = [[leaf(m, j, k, side, path) for path in a] for side in (0, 1)]
            assert values[0] == values[1]
            kernels.append((weight(m, j, k), *values))
    total = 0
    for word in product(range(m), repeat=n):
        for j in range(m):
            left, right = [0]*m, [0]*m
            # Positions of one color induce the same law for each target.
            for i, symbol in enumerate(word):
                w, f, g = kernels[m*j + i % m]
                left[f[symbol]] += w
                right[g[symbol]] += w
            assert left == right and sum(left) == 4*n
        total += 1
    assert total == m**n
    return total, total*m


def corruptions(m):
    """Use n such that the claimed corruption radius includes one change."""
    n = m*(3*m+1)
    cases = 0
    for j in range(m):
        probs = [weight(m, j, i % m) for i in range(n)]
        # Only one position occurs anywhere in a sampled depth-three tree.
        assert sum(probs) == 4*n and max(probs) == 3*m+1
        assert Q(max(probs), 4*n) == 1/(Q(4, 3*m+1)*n)
        for c in range(m):
            clean = [0]*m
            for i, w in enumerate(probs):
                a = leaf(m, j, i % m, 0, (c,)*3)
                assert a == leaf(m, j, i % m, 1, (c,)*3)
                clean[a] += w
            # At every target, 4T(F)-3F is exactly uniform.
            assert [x - 3*n*(a == c) for a, x in enumerate(clean)] == [n//m]*m
            minimum = 4*n
            for i, w in enumerate(probs):
                old = int(leaf(m, j, i % m, 0, (c,)*3) == c)
                for b in range(m):
                    if b == c:
                        continue
                    new = leaf(m, j, i % m, 0, (b,)*3)
                    assert new == leaf(m, j, i % m, 1, (b,)*3)
                    # Only the contribution of position i can change.
                    success = clean[c] + w*(int(new == c)-old)
                    minimum = min(minimum, success)
                    cases += 1
            assert minimum == 3*n
    return cases


if __name__ == "__main__":
    results = [symbolic(m) for m in range(2, 13)]
    paths, equations = map(sum, zip(*results))
    print(f"m=2..12: {paths} weighted transcript terms, {equations} coordinate residuals zero modulo the cubic")
    sizes = [(2, 14), (3, 9), (4, 8), (5, 5)]
    words, laws = map(sum, zip(*(deterministic(m, n) for m, n in sizes)))
    print(f"(m,n)={sizes}: {words} words, {laws} target-color comparisons, identical output laws")
    cases = sum(corruptions(m) for m in range(2, 13))
    print(f"m=2..12, n=m(3m+1): smoothness and uniform defects verified, {cases} single changes, minimum success 3/4")
