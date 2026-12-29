"""Test an existential failure against positive error mass on small finite supports."""
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

tests = 0
for r in range(5):
    for wrong in product((0, 1), repeat=2**r):
        error = Q(sum(wrong), 2**r)
        assert bool(error) == any(wrong)
        assert not error or error >= Q(1, 2**r)
        tests += 1
print(tests, "patterns checked on 1 to 16 equally likely outcomes")
