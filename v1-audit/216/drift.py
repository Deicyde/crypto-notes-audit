"""Recompute the margins from the integer lower bounds, without floats."""
from fractions import Fraction as Q

N0 = 525000  # exponent in the order lower bound
R = 2**18 + 241
assert N0 - 2*R == 230
s = Q(1, 2**24)
kappa = 1-Q(2,10**9)
loss = Q(1,10**12)
def mass(n):
    return kappa**2 * Q(n,10**7) - loss

red, blue, rr, bb = map(mass,[5000008,4999977,4599419,4599387])
assert red + blue < 1 and rr + bb < 1
low, high = red-s-Q(1,2), Q(1,2)-blue+s
assert Q(73,10**8) < low < high < Q(237,10**8)
assert Q(73,10**8) * 2**115 > 2**94
cut = Q(3,2)*(1-rr-bb)+s
limit = Q(1202,10**4)
moves = Q(69,10**7)
assert high < moves
slack = limit - cut - 3*moves
assert slack > 0
for c in (3,9):
    exponent = s*s*2**(N0-2*R)/(2*c*c)
    assert exponent > 2**174
    print("tail exponent divided by 2^174, c =",c,":",exponent/2**174)

def exact_decimal(x):
    bits = x * 10**25
    assert bits.denominator == 1 and 0 < bits < 10**25
    return "0."+str(bits.numerator).zfill(25)

print("red excess interval", exact_decimal(low), exact_decimal(high))
print("cut upper bound before changes", exact_decimal(cut))
print("cut upper bound after changes", exact_decimal(cut+3*moves))
print("remaining margin", exact_decimal(slack))
