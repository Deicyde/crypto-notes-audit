"""Check zero expected error versus perfect recovery on finite supports."""
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

cases = 0
for weights in product(range(3), repeat=3):
    if not sum(weights):
        continue
    for errors in product(range(3), repeat=3):
        mean_numerator = sum(a*b for a,b in zip(weights,errors))
        assert (mean_numerator == 0) == all(not e for w,e in zip(weights,errors) if w)
        cases += 1
print(cases, "weighted error patterns including zero-mass keys")
