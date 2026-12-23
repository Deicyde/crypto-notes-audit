"""Exact, scalar instance of note 211, Section 6.1.

Compare only information visible to IsFamily. The alternative is deliberately
not a uniform choice of the solution polynomial as required by IsSweep.
"""

if not __debug__:
    raise RuntimeError("Run this check without Python optimization.")

from collections import Counter
from fractions import Fraction
from math import isqrt

q = 257
assert all(q % j for j in range(2, isqrt(q) + 1))
assert q >= 4 ** (2 ** 2)
K = range(q)

# d=1, one scalar, F=0. The initial u is independent uniform in both
# experiments, so fix it arbitrarily. Every f(t)=a*t+b satisfies F(f)=0.
# For a=0, sample every b with weight 1. For a!=0 take b=0
# with weight q. This keeps a uniform. All probabilities use integer counts.
jets = Counter()
groups = Counter()
per_alpha = Counter()
for alpha in K:
    for a in K:
        for b in (K if a == 0 else [0]):
            weight = 1 if a == 0 else q
            p = (a * alpha + b) % q
            jets[p, a] += weight
            groups[alpha, a] += weight
            per_alpha[alpha] += weight

# A true uniform sweep has each (p,a) with mass 1/q^2, since each alpha
# and (p,a) give exactly one b. The alternative has precisely this law.
assert len(jets) == q**2 and set(jets.values()) == {q}
assert set(per_alpha.values()) == {q**2}
assert len(groups) == q**2 and set(groups.values()) == {q}
# Given each alpha one observes q outcomes of relative weight 1/q^2
# and q-1 of weight 1/q. Entropy is measured in base q.
conditional_jet_entropy = q * Fraction(2, q**2) + (q - 1) * Fraction(1, q)
assert conditional_jet_entropy == Fraction(258, 257) < 2
print("Distinct equally probable jets (p,a):", len(jets))
print("Entropy given u in both models: 2")
print("Entropy given u and alpha in a uniform sweep: 2")
print("Entropy given u and alpha under the alternative:", conditional_jet_entropy)
