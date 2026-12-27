"""Exact checks for Note 207. No nonstandard packages. Python 3.10+."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, prod

if not __debug__:
    raise SystemExit('Assertions are required.')


def score(counts, negative):
    # Squared length in the three cube-root directions, before normalization.
    a,b,c = (n-2*k for n,k in zip(counts,negative))
    return a*a+b*b+c*c-a*b-b*c-c*a


def sizes(n):
    return tuple(sum(comb(n,j) for j in range(r,n+1,3)) for r in range(3))


def full_tail(n):
    # Every sign assignment of degree <= n-1 has even support. Enumerate
    # all three counts, with binomial multiplicities for nonsymmetric tables.
    counts = sizes(n)
    best = num = -1
    for a,b in product(range(counts[0]+1),range(counts[1]+1)):
        for c in range((a+b)%2,counts[2]+1,2):
            k = (a,b,c)
            v = score(counts,k)
            if v >= best:
                if v > best:
                    best, num = v, 0
                num += prod(comb(t,j) for t,j in zip(counts,k))
    e = (-1)**n
    m = (2**n-e)//3
    assert counts == tuple(m + (e if (n+r)%3==0 else 0) for r in range(3))
    if n==3:
        assert (best,num) == (27,4)
    else:
        assert (best,num) == ((2*m+e)**2,2)
    print(f'n={n}, counts={counts}, degrees <= {n-1}: squared numerator={best}, winners={num}')
    return best


def two_top_layers(n):
    # Process each input once. A key records three negative counts and
    # the XOR of the points on which the output is 1.
    counts = sizes(n)
    ways = Counter({(0,0,0,0): 1})
    for x in range(1<<n):
        t = x.bit_count()%3
        def add_point(k):
            return (k[0]+(t==0), k[1]+(t==1), k[2]+(t==2), k[3]^x)
        ways.update({add_point(k): v for k,v in ways.items()})
    good = Counter()
    for (a,b,c,u),v in ways.items():
        if u==0 and (a+b+c)%2==0:
            good[score(counts,(a,b,c))] += v
    assert sum(good.values()) == 2**(2**n-n-1)
    best = max(good)
    print(f'  degrees <= {n-2}: squared numerator={best}, winners={good[best]}')
    return best


def large_n():
    # Machin's identity gives pi = 16 atan(1/5) - 4 atan(1/239).
    # The partial sums for the two sides are alternating bounds.
    def atan(m,k):
        return sum(Q((-1)**j,(2*j+1)*m**(2*j+1)) for j in range(k))
    lo,hi = Q(31415,10000),Q(31416,10000)
    assert lo < 16*atan(5,4)-4*atan(239,3)
    assert hi > 16*atan(5,5)-4*atan(239,2)
    x = 11*lo*lo/240
    excess = sum(x**i/factorial(i) for i in range(5)) - hi/2
    assert excess > Q(1,1000)
    print('exp(11 pi^2/240) - pi/2 > 1/1000')


if __name__ == '__main__':
    for n in range(1,10):
        top = full_tail(n)
        if 2 <= n <= 5:
            lower = two_top_layers(n)
            assert (top==lower) == (n==3)
    large_n()
