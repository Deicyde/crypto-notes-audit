"""Check the normalization of a two-outcome basis-state example."""
from fractions import Fraction as Q

total = Q(0)
for m in (0, 1):
    # The target basis state has probability one. The sole public label has mass one.
    diagonal = [int(out == m) for out in (0,1)]
    assert sum(diagonal) == 1
    total += Q(diagonal[m], 2)
assert total == 1 and 2**0 == 1
print("Both basis inputs have unit success probability. Uniform mean = 1.")
