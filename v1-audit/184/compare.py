"""Check the aligned equations and the resulting incompatibility bounds."""
from itertools import product
from fractions import Fraction as Q

# GF(4) = GF(2)[t]/(t^2+t+1). Tests polynomial identities, not PCP parameters.
def mul(x,y):
    z=(x if y&1 else 0)^((x<<1) if y&2 else 0)
    return z^7 if z&4 else z

def weight(name,point):
    a,b=point
    return mul(a if name&1 else a^1,b if name&2 else b^1)

# Single input and no gates with output the input. Bit constraints at every
# corner in the text. Input, two constants and an output check in Lean.
N=0
from itertools import permutations
for inp,b,c,free in permutations(range(4)):
    for other in set(range(4))-{inp}:
        def corner(i): return (i&1, i>>1)
        def diff(x,y,z,a,d,e):
            def w(i,j,k): return mul(weight(i,x),mul(weight(j,y),weight(k,z)))
            p=mul(w(inp,other,inp),e^1)
            for i in range(4):
                p ^= mul(w(i,i,i),mul(a,d)^e)
            lean=(mul(w(inp,inp,inp),mul(a,d)^e)^mul(w(b,b,b),e)
                  ^mul(w(c,c,c),e^1)^mul(w(inp,b,c),a^1))
            return p^lean
        for r in range(4):
            for i,k in [(b,0),(c,1)]:
                assert diff(*([corner(i)]*3),r,r,r)==mul(r,r)^k
                N+=1
        for x in product(range(4),repeat=2):
            for r in range(4):
                assert diff(x,corner(c),corner(c),r,1,1)==mul(weight(c,x),r^1)
                N+=1
print('aligned corner and slice checks',N,'with 24 namings and 3 auxiliary choices')
q=2**46
assert Q(7,8)**3>Q(1,2)
assert Q(2+18,q)<1
near=(1-Q(42,q)-Q(3,2**17)-Q(1,2**49))/8
perfect=(1-Q(42,q))/8
assert perfect>near>Q(124997,10**6)
print('at j=23, other rejection at least',near,'or',perfect,'when perfect')
assert Q(7,8)**3-Q(1,8)>Q(1,2)
assert Q(1,2**49)+Q(5,2**17)<1-Q(42,q)
distance=(1-Q(18,q))*(1-Q(1,q))-Q(2,2**17)
assert distance>Q(999984,10**6)
print('lower bound on symbol distance at j=23',distance)
# Every nonzero functional over GF(4) has one quarter of the vectors in its kernel.
for a,b in product(range(4), repeat=2):
    if a or b:
        assert sum(mul(a,x)==mul(b,y) for x,y in product(range(4),repeat=2))==4
