"""A finite check of the capped schedule, independent of the machine library."""
from math import isqrt

def logstar(n):
    # Compare to towers starting at one, rounding the log upward each time.
    k=0
    while n>1:
        n=(n-1).bit_length()
        k+=1
    return k

assert [logstar(n) for n in (1,2,3,4,5,16,17,65536,65537)]==[0,1,2,2,3,3,4,4,5]

def tick(a,n):
    cap=min(2*(a+1)*n*n,n**3)
    return 1 << (cap.bit_length()-1)

seen=late=early=nonpowers=costs=0
for a in range(129):
    for n in range(2,513):
        seen+=1
        t=tick(a,n)
        assert n<=t<=n**3 and t<=2*(a+1)*n*n and not t&(t-1)
        assert 2*t>min(2*(a+1)*n*n,n**3)
        s=isqrt(logstar(n))
        d=logstar(t)
        for C in (0,1,2,3,17,65537):
            m1=(C*t+d-1)//d
            m2=(m1+n)*(s+1)
            assert m2*s<=2*((C+1)*t+n*n)<=2*(2*(C+1)*(a+1)+1)*n*n
            costs+=1
        if n>=2*(a+1):
            late+=1
            assert t>(a+1)*n*n
            if a%2==0:
                assert t>=a//2*(n*n+1)
        else:
            early+=1
        if a and a%2==0:
            old=(a+1)*n*n
            assert old & (old-1)
            nonpowers+=1
assert tick(0,3)==16
assert not 10<=9 and 10<=tick(0,3)
print('pairs',seen,'late',late,'early',early)
print('non-power deadlines with a=2K and K positive',nonpowers)
print('first acceptance at 10, accepted by 9?',10<=9,'by 16?',10<=tick(0,3))
print('quadratic cost comparisons',costs)
