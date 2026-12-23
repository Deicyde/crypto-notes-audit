"""Finding 64. Compare powers through their exponents. No giant sets are built."""
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Run without Python optimization.")

n = 2**28
t = 2**26
r = t + (26*t)//(40*28)
assert r == 68_666_748 and n//4 == t <= r <= n//3
assert n - r + 1 >= 2**27

# Two representative choices have joint probability p. Their
# ordered products occupy at most (4^n)^2 permutations.
p = F(n-1, n)**2
assert p*p > F(1, 2) > F(1, 16)
product_bits = 4*n
# Every row has at most 2^product_bits destinations from those products.
# Summing row collision bounds gives (n)_r * p^2 / 2^product_bits.
tuple_bits = 27*r
simple = 27*t - product_bits - 4
strong = tuple_bits - product_bits - 1
assert 4*simple == 11*n - 16
assert (simple, strong) == (738_197_500, 780_260_371)
assert strong > simple > 0
print('n =',n,'t =',t,'target =',r)
print('Probability of choosing two representatives =',p)
print('Squared probability > 1/2')
print('Ordered product count <= 2^%d' % product_bits)
print('Number of starting tuples >= 2^%d' % tuple_bits)
print('Two-step collision score > 2^%d > 2^%d' % (strong, simple))

# n! includes n/2 factors of size at least n/2 = 2^27.
factorial_bits = 27*(n//2)
gap = factorial_bits - product_bits
assert n//2 == 2**27 and n*n == 2**56
assert 2*gap == 19*n and gap > 56
assert p - F(1, n*n) == 1 - F(2,n) > 1 - F(3,n)
print('Uniform mass of representative products <= 2^(-%d) < 1/n^2' % gap)
print('Two-step total variation distance from uniform > 1 - 2/n')
