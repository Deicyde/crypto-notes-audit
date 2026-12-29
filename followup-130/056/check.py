"""Compare maximizing a key-dependent choice with averaging the row maxima."""
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

cases = 0
for a,b,c,d in product(range(5), repeat=4):
    errors = ((a,b),(c,d))
    best = max(sum(errors[i][choice[i]] for i in range(2)) for choice in product(range(2),repeat=2))
    assert best == sum(map(max,errors))
    cases += 1
print(cases, "two-key, two-message error tables checked")
