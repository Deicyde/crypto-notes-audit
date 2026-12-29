"""Test the quantifiers of function equality on finite error tables."""
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

tables = 0
for table in product((0, 1), repeat=3 * 2 * 2):
    # Three tapes, two circuits and two possible inputs per circuit.
    all_bad = {r for r in range(3) if any(table[4*r:4*r+4])}
    for c in range(2):
        wrong_function = {r for r in range(3)
                          if any(table[4*r+2*c+x] for x in range(2))}
        assert wrong_function <= all_bad
    tables += 1
print(f"Checked the event inclusion on {tables} error tables.")
labels = range(4)
pointwise = [Q(sum(r == x for r in labels), 4) for x in labels]
function_error = Q(sum(any(r == x for x in labels) for r in labels), 4)
assert max(pointwise) == Q(1, 4) and function_error == 1
print(f"Four-input example, worst individual error {max(pointwise)}, function error {function_error}.")
