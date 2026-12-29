"""Compare a mean with a uniform upper bound using level-5 rates."""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

ceiling = Q(1, 2**256)
mean = Q(1, 2**264)
rates = [ceiling]+[Q(0)]*255
assert max(rates) == ceiling and sum(rates)/len(rates) == mean
print("Ratio of fixed-key to mean allowance", max(rates)/mean)
