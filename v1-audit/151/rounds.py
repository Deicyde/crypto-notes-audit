"""Integer checks for the finite comparison. No tower is materialized."""
from itertools import product

def B(c):
    return (1 << (c+9))*c*c

def data(c):
    m = 2**(c+1)
    return 10*c*c*m*m, 10*c*m

def logup(n):
    return (n-1).bit_length()

def logcap(c):
    D,q = data(c)
    return logup(96*c*c*(10*c)**3)+3*(q+1)*logup(D)

for c in range(1,513):
    D,q = data(c)
    assert D >= 2 and q >= 2**c
    assert logcap(c) <= B(c)
    # P(c) / next(c) after cancelling the common power of D
    assert c*D**3 >= 1
D,q = data(3)
r1 = 2*3*48*30**3*D**(3*q)
assert r1 > 8*400*B(400)
print("Printed exponent caps checked for c=1..512")
print("next(3) bits",r1.bit_length(),"required bits",(8*400*B(400)).bit_length())
# log(8*y*B(y)) <= 2^b + 12 + 3b < 2^(b+1) for y <= 2^b,
# b>=5. Check the smaller b around the transition plus selected larger b.
for b in [*range(5,200),256,512,1024,4096]:
    assert (1 << b) > 12 + 3*b
    assert b+1 < 8*b

# The obstruction scales with log n. Check each t on the smallest permitted
# B and a larger integer. For r>=t the comparison follows from induction.
checks=0
for t in range(2,129):
    for b in (B(400), B(400+t)):
        N = 8*t*b
        v = (t-1)*N+1
        assert N+1 <= v < t*(N-2*b-1)
        assert 176*2 <= 400
        for r in range(1,t):
            l = (v+r-1)//r
            assert l>=N and r*(l-1)<v<=r*l
            checks += 1
print("Shorter round choices checked",checks)

# Test the induction on nested subcubes independently. Replace eta by
# arbitrary small positive integers and try all possible excesses
# 0 <= k mod product(eta) < product(eta) at the paper cutoff.
trials=0
for c,t,mu in product(range(1,6),range(1,5),range(1,6)):
    for factors in product(range(1,4),repeat=t):
        C=[c]; P=[1]
        for h in factors:
            C.append(2*C[-1]**2*h)
            P.append(P[-1]*h)
        for excess in range(P[-1]):
            k=C[-1]*mu+excess
            height=k
            for j,h in enumerate(factors,1):
                height//=h
                assert height==k//P[j] and height>=mu
                assert C[j]*height>=c*c*k
            trials+=1
print("Nested floors and size checks",trials)

# All parameters for the three choices of k, through n=4096.
cases=0
for c in range(1,65):
    for n in range(2,4097):
        k=(n+1)//2
        assert 3*k<=2*n and n<=(c+1)*k
        assert c*(n-k)==c*(n//2)
        if n>=c*(c+1):
            k=(n+c)//(c+1)
            assert 3*k<=2*n and n<=(c+1)*k
            assert (c-1)*n<=c*(n-k)
            cases+=1
print("Parity and inverter size checks",cases)
