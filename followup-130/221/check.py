"""Evaluate the two constant gaps in the independent second half of Corollary 8.1."""
from fractions import Fraction as Q
from math import comb


def majority_error(t, p):
    return sum(comb(t, j) * p**j * (1-p)**(t-j) for j in range(t//2+1, t+1))


paper = Q(9, 10) * Q(1, 3) + Q(1, 10)
lean = Q(4, 9)
assert paper == Q(2, 5) < Q(1, 3) + Q(1, 10) < lean < Q(1, 2)
for p, first in [(paper, 5), (lean, 15)]:
    assert all(majority_error(t, p) > Q(1, 3) for t in range(1, first, 2))
    err = majority_error(first, p)
    assert err < Q(1, 3)
    print(f"Error {p}, first odd repeat count below 1/3 = {first}, error at that count = {err}")
