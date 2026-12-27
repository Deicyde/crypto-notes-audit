"""Rational endpoint certificates for the written diameter argument.

Uses no floats. The inequalities away from the endpoints follow from the
monotonicities proved in README.md. Run with assertions enabled.
"""

from fractions import Fraction as F
from math import factorial


def exp_interval(x, m=100):
    # Bound the tail above by a geometric series starting at term m+1.
    assert 0 < x < m + 2
    lower = sum(x**i / factorial(i) for i in range(m + 1))
    first = x**(m + 1) / factorial(m + 1)
    return lower, lower + first / (1 - x / (m + 2))


def bracket_log(x, a, b):
    assert exp_interval(F(a))[1] < x < exp_interval(F(b))[0]


N = 5 * 2**28
K = 2**13
L, U = F(21), F("21.1")
lo, hi = F(3), F("3.1")
s = F(15, 32) - F(1, N)
b = F(601, 10000)
bracket_log(N, L, U)
bracket_log(2, "0.69", "0.697")
assert 43 * F("0.697") < 30
assert exp_interval(lo)[1] < L < U < exp_interval(hi)[0]
assert exp_interval(F("0.8"))[0] * s > 1
print(f"N={N}, 21 < ln N < 21.1, 3 < ln ln N < 3.1, 0.69 < ln 2 < 0.697.")

assert N * hi / L**2 < 10**7
assert 3 * (10**6 * U**2 / lo + 1) < N
assert 2 * F(17, 16) * F(15, 32) == F(255, 256)
print("Small-degree constant < 10^7. Initial t < n/3. Doubled trace uses 2(t+j) <= 255n/256.")

assert (2**40 * L)**3 > N
print("At N, the original 40-step numerical comparison with exp(N^(1/3)) fails.")
assert b + 1 / (s*N) < (1 - F("0.8") / L) / 16
assert s * (1 + b)**13 > 1
assert F(15, 32) * (1 + b)**12 < 1
print("Thirteen increments suffice, including integer rounding.")

assert 192**4 > N
assert 2*K*(F("0.7") + 2*U + 192*(1+U)) / N < F("0.053")
assert (F(1, 12) - F(1, N)) * F("0.69") > F("0.057")
assert F("0.004") * N > U
assert 16 < 49 * (F(1, 3) - F(1, N))
assert 4*K*50 < N
print(f"High levels <= 1/n. Low levels <= 49/n. Uniformity error <= {4*K*50}/n < 1.")

assert 8*K == 2**16 and 16 * F("0.7") < L
assert 4 * 10**6 + 8 + 30 + 1 < 10**7
print("Large-degree constant <= 4,000,039. Uniform constant 10^7 works for all n >= 3.")
