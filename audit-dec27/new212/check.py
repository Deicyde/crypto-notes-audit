"""Independent checks over F2 with two variables. Bit i of a homogeneous
polynomial of degree e represents the coefficient of x^i y^(e-i)."""
from collections import Counter
from itertools import product


def mul(a, b):
    out = 0
    while b:
        if b & 1:
            out ^= a
        a <<= 1
        b >>= 1
    return out


def xor_sum(terms):
    out = 0
    for x in terms:
        out ^= x
    return out


def multiply(a, b):
    return tuple(tuple(xor_sum(mul(x, y) for x, y in zip(row, col))
                       for col in zip(*b)) for row in a)


def scaled_identity(r, c):
    return tuple(tuple(c if i == j else 0 for j in range(r)) for i in range(r))


def power(a, n):
    b = scaled_identity(len(a), 1)
    for _ in range(n):
        b = multiply(b, a)
    return b


def rank(rows):
    basis = {}
    for row in rows:
        while row:
            k = row.bit_length()
            if k not in basis:
                basis[k] = row
                break
            row ^= basis[k]
    return len(basis)


def dimensions(matrices, degrees, stop):
    r = len(matrices[0])
    assert all(len(a) == r and all(len(row) == r for row in a) for a in matrices)
    assert all(multiply(a, b) == multiply(b, a) for a, b in product(matrices, repeat=2))
    result = []
    for e in range(stop + 1):
        columns = []
        for matrix, degree in zip(matrices, degrees, strict=True):
            for col in zip(*matrix):
                for i in range(e - degree + 1):
                    columns.append(sum(p << (j * (e + 1) + i) for j, p in enumerate(col)))
        result.append(r * (e + 1) - rank(columns))
    return result


def expected(degrees, stop):
    seq = list(range(1, stop + 2))
    for d in degrees:
        seq = [t - (seq[e - d] if e >= d else 0) for e, t in enumerate(seq)]
    cut = next((i for i, v in enumerate(seq) if v <= 0), len(seq))
    return seq[:cut] + [0] * (len(seq) - cut)


def actual(a, b, degrees, stop):
    pencil = tuple(tuple((c << 1) ^ d for c, d in zip(u, v)) for u, v in zip(a, b))
    triple = scaled_identity(2, 2), scaled_identity(2, 1), pencil
    return dimensions([power(t, d) for t, d in zip(triple, degrees)], degrees, stop)


if __name__ == "__main__":
    a, b = ((1, 1), (0, 1)), ((1, 0), (1, 1))
    for degrees in ((1, 1, 2), (1, 2, 1), (2, 2, 2), (2, 4, 4)):
        got, goal = actual(a, b, degrees, 6), expected(degrees, 6)
        assert got == [2 * (x + int(degrees == (2, 4, 4) and i == 4))
                       for i, x in enumerate(goal)]
        print(degrees, "prediction", goal, "rank-two dimensions", got)
    ordinary = dimensions([scaled_identity(1, c) for c in (4, 1, 2)], (2, 4, 4), 6)
    assert ordinary == expected((2, 4, 4), 6)
    print("Ordinary forms x^2, y^4, xy^3", ordinary)
    identity = scaled_identity(2, 1)
    matrices = [(bits[:2], bits[2:]) for bits in product(range(2), repeat=4)]
    order = {m: next((i for i in range(1, 7) if power(m, i) == identity), None)
             for m in matrices}
    count = Counter()
    for a, b in product(matrices, repeat=2):
        if order[b] is None:
            assert actual(a, b, (1, 2, 1), 1)[1] > 0
            count["singular B"] += 1
        else:
            d = 2 * order[b]
            assert expected((2, d, d), d)[d] == 0
            assert actual(a, b, (2, d, d), d)[d] == 2
            count[f"d={d}"] += 1
    assert sum(count.values()) == len(matrices)**2 == 256
    print("All 256 pencils with fixed first two matrices", sorted(count.items()))
