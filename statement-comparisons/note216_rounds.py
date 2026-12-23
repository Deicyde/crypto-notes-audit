"""Rational comparisons for the two round witnesses in note 216.

The analytic steps bounding Gaussian densities are given in the report.
Grid coordinates below are integers in units of delta. The paper's p
entries are unscaled. Multiply by delta to get Lean's masses.
"""

if not __debug__:
    raise RuntimeError("Run this check without Python optimization.")

from fractions import Fraction as Q

delta, tau, sigma = Q(1, 32), Q(3, 64), Q(1, 8)
kappa = 1 - Q(2, 10**9)
beta2 = (1 - tau**2) / 2
box = range(-176, 177)
messages = range(-5, 6)
views = 4 * len(messages)**2
assert Q(1, 2) < kappa < 1
assert 1 / (3 * tau) > 7 and delta / tau < 1

# A. All entries are zero except (round, x, z, message) below.
paper = {(0, 0, 192, -5): Q(1, 4), (1, 0, 272, 5): Q(1, 10**6)}
p0, p1 = paper.values()
assert max(p0, p1) < Q(1, 3)  # phi_1(0) > 1/3
assert delta * 192 == 6 and delta * 272 == Q(17, 2)
assert 192**2 < 272**2 * beta2 < 193**2
assert 7 * (1 - (delta / tau)**2 / 2) > 3
assert 6 > Q(115, 64)  # the pinned-red label has probability > 1/2
paper_lower = (delta / 2)**3 * 7 * 3 * Q(1, 2) * p0**2
assert paper_lower > p1
assert all((192 - y)**2 * (delta / tau)**2 / 2 > 56 for y in box)
lean_upper = len(box)**3 * views * Q(2, 5)**56
assert lean_upper < delta * p1
print("A. Paper RHS >", paper_lower, "> p1 =", p1)
print("A. Lean RHS <", lean_upper, "< scaled p1 =", delta * p1)

# B. Start with a zero table. Only the entry shown below is nonzero.
lean = {(1, 0, 0, 5): Q(1, 10**100)}
p1 = lean[1, 0, 0, 5]
assert 0 < p1 < Q(1, 3)
assert sigma * 15 > Q(115, 64) and 16**2 // 2 == 128
noise_lower = Q(1, 4) * delta * 7
density_lower = delta / 3
chance_lower = Q(1, 3**129)
lean_lower = noise_lower**2 * density_lower**2 * chance_lower
assert lean_lower > delta * p1
print("B. Paper RHS = 0 < p1 = 10^-100")
print("B. Lean RHS >", lean_lower, "> scaled p1 = 10^-100 / 32")
