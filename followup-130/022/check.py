"""Check projection from simultaneous to per-task correctness."""
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

tests = 0
for a,b,c in product(range(16), repeat=3):
    simultaneous_error = (a|b|c).bit_count()
    worst_individual = max(x.bit_count() for x in (a,b,c))
    assert worst_individual <= simultaneous_error
    tests += 1
print(tests, "triples of failure sets on a four-element space")
