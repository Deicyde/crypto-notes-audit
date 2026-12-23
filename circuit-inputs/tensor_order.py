"""Test the tensor order in Note 145, Lemma 8.5. Python 3, standard library."""
from fractions import Fraction as F
from itertools import product
from math import prod

N, h, lam = 3, 2, F(1, 16)
U = ((F(1, 2),) * 2,) * 2
W = tuple(tuple(U[x][y] + lam * (int(x == y) - U[x][y])
                for y in range(2)) for x in range(2))
points = tuple(product(range(2), repeat=N))
sets = [frozenset(i for i, bit in enumerate(z) if bit) for z in points]
mu = {J: sum((-1)**len(I-J) for I in sets if J <= I and len(I) <= h)
      for J in sets}
assert sum(mu.values()) == 1
assert all(mu[J] == (1, -1, 1, 0)[len(J)] for J in sets)


def error_matrix(concatenate):
    def at(x, y):
        acc = 0
        for J, weight in mu.items():
            ops = ([U] * len(J) + [W] * (N - len(J)) if concatenate
                   else [U if i in J else W for i in range(N)])
            acc += weight * prod(A[a][b] for A, a, b in zip(ops, x, y))
        return acc - prod(U[a][b] for a, b in zip(x, y))

    return [[at(x, y) for y in points] for x in points]


def spectrum(matrix):
    # The eight orthogonal Walsh vectors span the space. Check the full
    # matrix-vector equations before taking maximum absolute eigenvalues.
    for k in points:
        v = [(-1)**sum(a*b for a, b in zip(k, x)) for x in points]
        out = [sum(a*b for a, b in zip(row, v)) for row in matrix]
        eigenvalue = out[0]  # v[0] = 1
        assert out == [eigenvalue * x for x in v]
        yield k, eigenvalue


indexed = dict(spectrum(error_matrix(False)))
grouped = dict(spectrum(error_matrix(True)))
bound = 2**N * lam**h
print(f"N={N} h={h} lambda={lam} upper bound={bound}")
print("mode indexed grouped")
for k in points:
    print("".join(map(str, k)), indexed[k], grouped[k])
norm = lambda eig: max(map(abs, eig.values()))
assert indexed[0, 0, 1] == 0 and grouped[0, 0, 1] == lam > bound
assert norm(indexed) == lam**3 <= bound < norm(grouped) == 2 * lam
print(f"indexed error norm={norm(indexed)} grouped error norm={norm(grouped)}")
