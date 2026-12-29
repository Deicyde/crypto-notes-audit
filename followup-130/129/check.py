"""Compare the maximum fixed-message error with the union using the same tape."""

from fractions import Fraction

if not __debug__:
    raise RuntimeError("Run without -O")
for n in range(1, 11):
    labels = range(1 << n)
    failures = [{r for r in labels if r == m} for m in labels]
    fixed = Fraction(max(map(len, failures)), len(labels))
    any_msg = Fraction(len(set().union(*failures)), len(labels))
    assert fixed == Fraction(1, 2**n) and any_msg == 1
    print(n, fixed, any_msg)
