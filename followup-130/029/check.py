"""Exhibit the difference between two quantifiers using finite labels."""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

for n in range(1,10):
    labels = range(2**n)
    bad = [{task} for task in labels]
    assert all(Q(len(event),len(labels)) == Q(1,2**n) for event in bad)
    assert set.union(*bad) == set(labels)
print("For n = 1 to 9 every task fails on one label, no label works for all tasks")
