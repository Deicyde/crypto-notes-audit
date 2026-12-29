"""Exact counts for the honest repetition rule, including the empty tuple."""
from fractions import Fraction as Q
from itertools import product

for repetitions in range(11):
    patterns = list(product(range(2), repeat=repetitions))
    misses = sum(not any(pattern) for pattern in patterns)
    assert Q(misses, len(patterns)) == Q(1, 2**repetitions)
    assert not any([0]*repetitions)
    print(f"R = {repetitions}, all-zero patterns = {misses} of {len(patterns)}")
