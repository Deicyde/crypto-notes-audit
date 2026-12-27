"""Exact bad-index certificates, then independent tests of the cleared matrices."""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt, lcm, prod

if not __debug__:
    raise RuntimeError("Enable assertions")

primes = (809,811,821,823)
indices = range(1,5)
r = 1009
def prime(p):
    return all(p % i for i in range(2,isqrt(p)+1))
assert all(prime(p) and p>16*50+1 for p in (*primes,r))
assert len(set(primes))==4

def h(i,z):
    return z[0]+i*z[1]

def length_parameter(j):
    p=primes[j-1]
    return (p-1)*p**(8*j-6)

def ratio(j,t,m):
    return prod(pow(p,8*t*(j-i),m) for i,p in enumerate(primes,1) if i!=j)%m

def bad(j):
    p=primes[j-1]
    assert (ratio(j,p-1,p*p)-1)%p==0 and ratio(j,p-1,p*p)!=1
    t=length_parameter(j)
    k,l=j*t,(2*j-1)*t
    a=(14,-2)
    b=(a[0]-k,a[1]+2*k-l)
    end=(b[0],b[1]-1)
    n=8*j-5
    m=p**(n+1)
    residue=ratio(j,t,m)-1
    assert residue%p**n==0 and residue//p**n!=0
    assert [i for i in indices if h(i,a)==h(i,b)]==[j]
    assert 5+8*(h(j,end)-h(j,a))+n==0
    assert 1+8*h(j,end)>0
    print('block',j,'prime',p,'valuation',n,'leading residue',residue//p**n,
          'multiplier valuation',1+8*h(j,end))
    return {j}

# Entries ordered by rows. 0=start, 1=inc, 2=halt, 3=Y_inc, 4=Down,
# 5=Right, 6=Left. Assign the other 35 isolated or unused Y vertices 7..41.
def mul(x,y):
    a,b,c,d=x
    e,f,g,h=y
    return (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)

def clear(x):
    den=lcm(*(v.denominator for v in x))
    return tuple(int(v*den) for v in x)

def wrap(s):
    return (1-16*s,16*s,-16*s,1+16*s)

def affine(i,j,z,c):
    scale=lambda a: 2**(3-a)*prod(primes)**(4+a)
    mu=prod(F(p)**(8*h(k,z)) for k,p in enumerate(primes,1))
    return (scale(j)*mu/scale(i),scale(j)*c,0,1)

def edge(s,t,i,j,z,c):
    a=clear(mul(mul(wrap(t),affine(i,j,z,c)),wrap(-s)))
    assert a[0]*a[3]-a[1]*a[2]>0
    return tuple(v%r for v in a)

desc=edge(1,1,0,0,(7,-1),0)
turn=edge(1,3,0,0,(7,-1),16)
loop=edge(3,3,0,0,(-1,2),0)
exit_inc=edge(3,2,0,0,(-1,2),16)
switch=edge(2,4,0,1,(0,1),0)
down=edge(4,4,1,1,(0,-1),0)
erase=edge(4,4,1,1,(0,-1),-16)
q=mul(wrap(0),affine(0,0,(0,1),17))
p=mul(affine(3,3,(-7,1),-1),wrap(-6))
R=clear((q[1]*p[0],q[1]*p[1],q[3]*p[0],q[3]*p[1]))
assert any(R) and R[0]*R[3]==R[1]*R[2]
R=tuple(v%r for v in R)

def apply(x,y):
    return tuple(v%r for v in mul(x,y))

def power(x,k):
    y=(1,0,0,1)
    while k:
        if k%2:
            y=apply(x,y)
        x=apply(x,x)
        k//=2
    return y

def block(j):
    t=length_parameter(j)
    k,l=j*t,(2*j-1)*t
    y=(1,0,0,1)
    for x in (desc,turn,power(loop,k-1),exit_inc,switch,erase,power(down,l-1),erase,down):
        y=apply(x,y)
    return y

failed={j:bad(j) for j in indices}
for triple in combinations(indices,3):
    survivors=set(indices).difference(*(failed[j] for j in triple))
    assert len(survivors)==1
    y=R
    for j in triple:
        y=apply(block(j),y)
    y=apply(R,y)
    assert any(y)
    print('blocks',triple,'good',min(survivors),'R W R mod',r,y)
