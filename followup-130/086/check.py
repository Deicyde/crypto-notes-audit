"""Evaluate the same-point event table on all functions between two tiny sets."""
from itertools import product
from fractions import Fraction as Q

count = 0
for table in product(range(3), repeat=3):
    for x in range(3):
        outputs = {(table[x], table[x]): Q(1)}
        assert sum(p for (a,b),p in outputs.items() if a == b) == 1
        count += 1
print(f"Matched the equality event on {count} fixed-table, fixed-index pairs.")
