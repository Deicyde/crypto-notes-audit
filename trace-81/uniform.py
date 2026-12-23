"""Exact checks of the lower bounds in Uniform.md, using only Python 3."""
from collections import Counter
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def residues(p, a):
    h = p**a
    q, d, ell = h*h, 2*h, h//p
    Q = q//p
    r = q-1-Q
    assert h > 2*p and d < Q-2*ell and Q//p <= Q-2*ell
    exponents = [(r+Q*i) % (q-1) for i in range(d+1)]
    peak = 0
    for i, e in enumerate(exponents):
        L, c = divmod(i, p)
        assert e == (r+L if not c else (c-1)*Q+L)
        peak = max(peak, e)
        assert peak == r+L
    assert [i for i, e in enumerate(exponents) if not e] == [1]
    terms = [p**i for i in range(2*a)]
    surviving = [(i, u) for i, e in enumerate(exponents) for u in terms
                 if not (e+u) % (q-1)]
    assert surviving == [(0, Q)]
    thresholds = [q-1-max(exponents[:n+1]) for n in (0, h, d)]
    assert thresholds == [Q, Q-ell, Q-2*ell]
    print(f"p={p} h={h} d={d} first degrees={thresholds} surviving pair={surviving[0]}")


def field(p, a):
    # In these two examples Z^(2a) + Z + (p-1) gives a field.
    # Every nonzero element is checked for an inverse below.
    n = 2*a
    q = p**n
    F = range(q)
    digits = [tuple(t//p**i % p for i in range(n)) for t in F]

    def encode(v):
        return sum((u % p)*p**i for i, u in enumerate(v))

    def times(x, y):
        v = [0]*(2*n-1)
        for i, s in enumerate(digits[x]):
            for j, t in enumerate(digits[y]):
                v[i+j] += s*t
        for i in range(2*n-2, n-1, -1):
            v[i-n] -= (p-1)*v[i]
            v[i-n+1] -= v[i]
        return encode(v[:n])

    add = [[encode([s+t for s, t in zip(u, v)]) for v in digits] for u in digits]
    negative = [encode([-s for s in u]) for u in digits]
    mul = [[times(x, y) for x in F] for y in F]
    assert all(1 in mul[t] for t in range(1, q))
    powers = [[1]*q]
    for i in range(q-1):
        powers.append([mul[x][powers[i][x]] for x in F])
    assert powers[q-1] == [0]+[1]*(q-1)
    return add, negative, mul, powers


def check_lines(p, a):
    h = p**a
    q, ell = h*h, h//p
    Q, F = q//p, range(q)
    r = q-1-Q
    add, negative, mul, power = field(p, a)

    def total(terms):
        out = 0
        for value in terms:
            out = add[out][value]
        return out

    trace = [total(power[p**i][x] for i in range(2*a)) for x in F]
    assert Counter(trace) == {i: Q for i in range(p)}
    # Rectangular commutators at m = j = 3 have the following two heights.
    loops = {(mul[power[h][x]][y], trace[x]*trace[y] % p) for x, y in product(F, repeat=2)}
    sums = {(add[t][s], (u+v) % p) for t, u in loops for s, v in loops}
    assert sums == set(product(F, range(p)))
    print(f"F_{q} trace(1)={trace[1]}, m=j=3, all {q*p} pairs of origin heights attained")

    def moment(values, degree):
        acc = 0
        for value, factor in zip(values, power[degree]):
            acc = add[acc][mul[value][factor]]
        return acc

    # At level two, w is the tensor square of the univariate weight.
    assert not any(moment(power[r], i) for i in range(Q))
    one_sum = total(mul[t][s] for t, s in zip(trace, power[r]))
    assert one_sum == p-1 and mul[one_sum][one_sum] == 1
    degree = Q-ell

    def check(values):
        for i in range(degree):
            assert not moment(values, i)
        # Degree exactly r+ell iff this next moment survives.
        return int(bool(moment(values, degree)))

    columns = [[bytearray(q) for _ in F] for _ in F]
    paired = 0
    full_rows = 0
    for y, t in product(F, repeat=2):
        row = []
        for x in F:
            c = add[t][negative[mul[power[h][x]][y]]]
            if x and y:
                f = add[1][negative[mul[power[h-1][t]][power[h*(h-1)][c]]]]
            elif y:
                f = negative[mul[power[q-h-1][t]][power[h][y]]]
            elif x:
                f = mul[power[q-2][c]][power[h][x]]
            else:
                f = 0
                assert add[1][negative[mul[power[h-1][t]][power[h*(h-1)][c]]]] == int(t == 0)
            factor = mul[power[r][x] if x else 1][power[r][y] if y else 1]
            value = mul[factor][power[Q][f]]
            row.append(value)
            columns[x][c][y] = value
            paired = add[paired][mul[value][mul[trace[x]][trace[y]]]]
        full_rows += check(row)
    full_cols = sum(check(columns[x][c]) for x, c in product(F, repeat=2))
    assert paired == 1 and full_rows == full_cols == q-1
    print(f"F_{q} m=3, points={q**3}, lines={2*q*q}, zero moments={2*q*q*degree}, pairing={paired}")
    print(f"F_{q} exact test degree={r+ell} attained on {full_rows} rows and {full_cols} columns")


if __name__ == "__main__":
    for params in ((2, 3), (3, 2), (2, 4), (5, 2), (3, 3), (7, 2), (2, 5), (11, 2)):
        residues(*params)
    for params in ((2, 3), (3, 2)):
        check_lines(*params)
