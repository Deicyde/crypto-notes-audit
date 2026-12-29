"""Compare agreement with successful decoding of a uniformly chosen message."""
from itertools import product
from fractions import Fraction as Q

options = (None, 0, 1)
def agree(a,b):
    return a is not None and a == b

assert not agree(None, None)
assert agree(0, 0)
tested = 0
for outcomes in product(options, repeat=4):
    runs = list(product(range(2), repeat=2))
    accepted = sum(agree(m, outcomes[2*m+b]) for m,b in runs)
    recovered = sum(Q(sum(outcomes[2*m+b] == m for b in range(2)),2) for m in range(2))/2
    assert Q(accepted,4) == recovered
    tested += 1
print(f"Agreement equals recovery for {tested} deterministic output tables.")
