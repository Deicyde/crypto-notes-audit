"""Exact inequalities for the published recurrence and the alternative diagonal proof."""
from fractions import Fraction as Q


def total(side, x):
    return sum(x**(i+j+1) for i in range(side) for j in range(side))


def margin(side, x):
    return total(side, x) - 2 * side


def seed(side, cost):
    numerator = sum(cost(i+j+1) for i in range(side) for j in range(side))
    return numerator, -(-numerator // (2 * side))


# Recurrence values at the parameters used by Lean. No floating-point logs.
A, B = Q(41, 50), Q(49, 60)
assert A**7 * 4 < 1 and B**24 * 128 < 1
assert Q(21, 1000) < margin(5, A) < Q(22, 1000)
assert Q(19, 1000) < margin(6, B) < Q(20, 1000)
print('paper width 5 at 41/50, excess over 10', margin(5, A))
print('audit width 6 at 49/60, excess over 12', margin(6, B))
seeds = [seed(3, lambda m: 1), seed(4, lambda m: 1 + (m <= 2)), seed(3, lambda m: 2 + (m <= 3))]
assert seeds == [(9, 2), (19, 3), (24, 4)]
print('sum and rounded loss at 7, 9, 12 lanes', seeds)
assert [h for h in range(2, 10000) if 24*((h-2)//7) > 7*(h-6)] == [2, 3, 4, 5, 9]
assert 7*(54-6) == 24*14
old = next(s for s in range(1, 8193) if (2*s)**7 >= 2**(2*(54-10)))
print('54 lanes, minimum states implied by the three displayed bounds', 2**((54-2)//7-1), old, 2**13)

# At the higher endpoint the unique qualifying square has side 6.
# At the lower endpoint none qualify. For side >= 13 the infinite sum suffices.
lo, hi = Q(81639, 100000), Q(81640, 100000)
assert hi/(1-hi)**2 < 26
for x, winners in [(lo, []), (hi, [6])]:
    assert [k for k in range(1, 13) if margin(k, x) >= 0] == winners
    print('qualifying squares at', x, winners)
assert margin(6, lo) < 0 < margin(6, hi)
# Compare 1/x to 2^t by clearing denominators, bracketing t within 0.00002.
assert hi**20000 * 2**5853 < 1
assert lo**100000 * 2**29267 > 1
print('best exponent for this comparison strictly between 0.29265 and 0.29267')
