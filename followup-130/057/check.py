"""Compare a fixed bit with a bit chosen as a function of the key pair."""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

rows = [(Q(1,4),0),(0,Q(1,4))]
fixed = [sum(column)/2 for column in zip(*rows)]
chosen = sum(max(row) for row in rows)/2
assert fixed == [Q(1,8),Q(1,8)]
assert chosen == 2*max(fixed) == Q(1,4)
for j in range(10):
    for n in range(2,1025):
        assert Q(2,n**(j+1)) <= Q(1,n**j)
print("The abstract factor-two bound is attained, with 10230 rate checks")
