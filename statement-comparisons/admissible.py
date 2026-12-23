"""Compare the two tests in note 209, Definition 5.5, on one Boolean cube."""

if not __debug__:
    raise RuntimeError("Run this check without Python optimization.")

from fractions import Fraction
from itertools import product

# Variables are numbered 1 through 4. The tuple at index 0 is the first bit.
kappa = b = j = 1
n, m = 4, 80
lives = (2, 1, 1, 1)
cube = list(product((0, 1), repeat=n))


def Q(x):
    return (1 - x[0]) * (1 + x[1] * x[2] * x[3])


def representative(x):
    return 1 - x[0]


def degree(P):
    """Recover the unique multilinear expansion by inclusion-exclusion."""
    coeff = {x: P(x) for x in cube}
    for i in range(n):
        for x in cube:
            if x[i]:
                coeff[x] -= coeff[x[:i] + (0,) + x[i+1:]]
    return max(sum(x) for x in cube if coeff[x] != 0)


def U(c):
    return {i for i, t in enumerate(lives, start=1) if t >= j + c}


assert max(lives) < m
assert 20 * degree(Q) == kappa * m and Q((0,) * n) != 0
assert len(U(0)) == n and U(b + 1) == set()
R = U(b) - U(b + 1)
assert R == {1}
# U_(b+1) is empty. The only possible W is empty, and the
# minimum for c >= b+1 of |W intersect U_c| + kappa*(c-1) is kappa*b.
D_star = kappa * b
window = list(range(D_star - 2 * kappa * b + 1, D_star + 1))
assert window == [0, 1]
B = {x for x in cube if Q(x)}
assert B == {x for x in cube if representative(x)}
assert degree(Q) == 4 and degree(representative) == 1
# In the shifted coordinates only D'=0 has a nonempty union.
assert {max(0, D - kappa * b) for D in window} == {0}
assert 0 < 0 + 2 * kappa * b
threshold = 3 * kappa * b
assert degree(representative) <= threshold < degree(Q)
freed = {x for x in cube if any(all(x[i] == y[i] for i in range(n)
                                    if i + 1 not in R) for y in B)}
ratio = Fraction(len(freed), len(B))
paper = max([1] + [ratio for D in window if degree(Q) <= threshold])
# The low-degree witness suffices, and no other nonempty union exists.
lean = max(1, ratio) if degree(representative) <= threshold else 1
assert (paper, lean) == (1, 2)
print("Degree of Q:", degree(Q))
print("Degree of same-support witness:", degree(representative))
print("Degree limit:", threshold)
print("Unshifted D values:", window)
print("Support size before and after freeing x1:", len(B), len(freed))
print("X_1 under the paper's condition:", paper)
print("X_1 under the Lean condition:", lean)
