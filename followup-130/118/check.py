"""Compare distribution entropy with support size under two-secret reweighting."""
from fractions import Fraction
from math import log2


def measures(probabilities):
    support = [p for p in probabilities if p > 0]
    assert sum(support) == 1
    return -sum(float(p) * log2(p) for p in support), log2(len(support))


# A single party receives the secret itself. Only the empty coalition is unauthorized.
for law in [(Fraction(3, 4), Fraction(1, 4)), (Fraction(1, 2), Fraction(1, 2))]:
    entropy, size = measures(law)
    print(f"Probability of 1 = {law[1]}, entropy = {entropy:.9f}, size = {size:g}")
    assert size == 1 and (entropy == 1) == (law[1] == Fraction(1, 2))
