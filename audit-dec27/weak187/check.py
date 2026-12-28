"""Integer tests of the conditional lift count and the dyadic clock."""
from itertools import product
from math import isqrt


def swapped(X, pad, q, rows):
    if X >= rows*q:
        return X, pad
    return (X//q)*q+pad, X%q


def last_down(X, pad, Q, q, r):
    j, y = swapped(-X % Q, pad, q, 2*r)
    return j, -y % q


def last_up(j, y, Q, q, r):
    X, pad = swapped(j, -y % q, q, 2*r)
    return -X % Q, pad


pairs = triangles = 0
for Q,q in [(Q,q) for q in (1,2,4,8) for Q in range(2*q,2*q+9)] + [
        (27,8), (64,8), (125,8), (125,27), (216,64)]:
    r = Q//(2*q)
    first = [[] for _ in range(q)]
    last = [[0]*Q for _ in range(q)]
    for X, pad in product(range(Q),range(q)):
        j,x = swapped(X,pad,q,r)
        assert swapped(j,x,q,r)==(X,pad)
        first[x].append(X)
        j,z = last_down(X,pad,Q,q,r)
        assert last_up(j,z,Q,q,r)==(X,pad)
        last[z][X] += 1
        pairs += 1
    assert all(len(w)==Q for w in first)
    assert all(sum(w)==Q for w in last)
    for x,y in product(range(q), repeat=2):
        z = -(x+y)%q
        # Enumerate all large completions and include their pad multiplicities.
        wins = sum(last[z][-(a+b)%Q] for a,b in product(first[x],first[y]))
        assert wins >= (r*q)**2*q
        assert 16*(r*q)**2*q >= q*Q**2
        triangles += 1
print(pairs, "edge and pad pairs, both bijections inverted")
print(triangles, "small zero triangles, full conditional counts passed")

count = 0
for i in range(1,33):
    k = 8*i
    for L in [k*k, k*k+1, 4*k*k+13, 10**6+k]:
        s = isqrt(L)
        b = L//k+1
        d = L-b
        assert (L+1).bit_length() <= s
        assert b>=8 and s+1<=b and d<=k*b
        assert i*(2*s+4*b+7)<=L
        for u in (1, 7, 43):
            for t in range(2*u,3*u+1):
                C = t*L//u-s
                assert t*d+u*b<=u*C and 2*d<=C
                count += 1
print(count,"clock and success margins passed")
