"""Check the #61 construction on an admissible field and a small exhaustive example."""
from itertools import product
from math import isqrt

if not __debug__:
    raise RuntimeError("Run without Python optimization.")

d = 3
q = 4294967311
assert q >= 4 ** ((d + 1) ** 2)
assert all(q % j for j in range(2, isqrt(q) + 1))
B = 2 * d**2 * 2**(d + 5)
assert B == 4608 and 3 < B
size = 2**d
print(f"d = {d}, Q = {q} prime, minimum Q = {4**((d + 1)**2)}, B2 = {B}")

# Columns of evaluation in the square-zero algebra. A mask specifies
# the coordinates contributing one epsilon rather than a constant term.
def jet(exponents, alpha, mod):
    out = []
    for mask in range(size):
        value = 1
        for j, (k, x) in enumerate(zip(exponents, alpha)):
            if (mask >> j) & 1:
                value *= k * x**(k-1) if k else 0
            else:
                value *= x**k
        out.append(value % mod)
    return out


def matrices(alpha, mod):
    # A, B, C are the three independent multiaffine blocks.
    # f1 = B, f2 = A + t1^2 B + fixed remainder, f3 = C.
    # The fixed remainder only translates the outputs.
    basis = list(product((0, 1), repeat=d))
    low = [jet(a, alpha, mod) for a in basis]
    high = [jet((a[0] + 2, *a[1:]), alpha, mod) for a in basis]
    z = [0]*size
    columns = [z + u + z for u in low]
    columns += [u + v + z for u, v in zip(low, high)]
    columns += [z + z + u for u in low]
    return columns


def rank(columns, mod):
    pivots = {}
    for column in columns:
        v = column[:]
        for j in range(len(v)):
            if v[j] == 0:
                continue
            if j not in pivots:
                inv = pow(v[j], -1, mod)
                pivots[j] = [x*inv % mod for x in v]
                break
            v = [(x - v[j]*y) % mod for x, y in zip(v, pivots[j])]
    return len(pivots)


for alpha in ((0, 0, 0), (1, 2, 3), (q-1, q-2, q-3), (1729, 91, 37)):
    m = matrices(alpha, q)
    output = rank(m, q)
    later = rank([v[size:] for v in m], q)
    point_given_later = rank([[v[0]] + v[size:] for v in m], q) - later
    jet_given_later = output - later
    assert (output, later, point_given_later, jet_given_later) == (24, 16, 1, 8)
    # Once f2 and f3 are supplied, all coefficients of B are known.
    # Append a copy of f1 to the coefficient list and test the rank change.
    known = [[int(i == j) for j in range(3*size)] for i in range(3*size)]
    full = [x + v[:size] for x, v in zip(known, m)]
    assert rank(full, q) - rank(known, q) == 0
    print(f"alpha = {alpha}: rank {output}, given later jets 1 and 8, given later polynomials 0 and 0")

# Over the tiny field compare all A,B for every alpha. Drop f3 because
# it is independent. This example only checks the algebra, not the field size.
checked = 0
for alpha in product(range(2), repeat=d):
    m = matrices(alpha, 2)
    assert rank(m, 2) == 24
    encoded = [sum(x << i for i, x in enumerate(v[:2*size])) for v in m[:2*size]]
    table = [0]
    for c in encoded:
        table += [t ^ c for t in table]
    assert len(table) == len(set(table)) == 65536
    # Position a + 256*b represents f2's two coefficient blocks.
    assert all((out & 255) == (table[(index >> 8) << 8] & 255)
               for index, out in enumerate(table))
    checked += len(table)
print(f"Binary algebra check: {checked} pairs at 8 evaluation points, all outputs distinct at each point.")
