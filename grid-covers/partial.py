"""Exact binary ranks for the full N_3 grid and a quarter of its equations erased.

Each legal row family is a polynomial in x,y,w with degrees at most 16,63,63.
In column coordinates put w=z+x^8 y. For the full test keep degrees in y above
16. For the partial test, impose that degree condition on (trace(x)=0, all y)
and on (all x, trace(y)=0). Each column has at least 32 known points and thus
has at most one extension. The reduced matrices have binary coefficients.
"""
from fractions import Fraction
from itertools import product
from math import comb

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def full(e):
    # X^64 = X. Preserve 63 at positive multiples of 63.
    return 0 if e == 0 else 1+(e-1)%63


def half(e):
    # On the 32 trace-zero elements reduce by X^32+X^16+X^8+X^4+X^2+X.
    polynomial = 1 << e
    trace = sum(1 << i for i in (32,16,8,4,2,1))
    while polynomial.bit_length() > 32:
        polynomial ^= trace << (polynomial.bit_length()-33)
    return tuple(i for i in range(32) if polynomial >> i & 1)


half_powers = [half(e) for e in range(521)]


def restrict(x,y):
    # Distinct tests get disjoint bit ranges. x,y are unreduced exponents.
    v = 0
    if full(y) > 16:
        for a in half_powers[x]:
            v ^= 1 << (a*47 + full(y)-17)
    for b in half_powers[y]:
        if b > 16:
            v ^= 1 << (32*47 + full(x)*15 + b-17)
    return v


def partial_rank():
    # Sparse in z, dense in the two streams of (x,y) tests for each z.
    pivots = {}
    for c in range(64):
        support = [i for i in range(c+1) if comb(c,i) % 2]
        for a,b in product(range(17),range(64)):
            vector = {}
            for i in support:
                bits = restrict(a+8*i,b+i)
                if bits:
                    vector[c-i] = bits
            while vector:
                j = max(vector)
                key = (j,vector[j].bit_length())
                if key not in pivots:
                    pivots[key] = vector
                    break
                for z,bits in pivots[key].items():
                    total = vector.get(z,0) ^ bits
                    if total:
                        vector[z] = total
                    else:
                        del vector[z]
    return len(pivots)


def full_rank():
    # A separate sparse elimination on triples, using binary subsets of c.
    pivots = {}
    for c in range(64):
        support = [i for i in range(c+1) if (i & c) == i]
        for a,b in product(range(17),range(64)):
            vector = {(c-i,full(a+8*i),full(b+i))
                      for i in support if full(b+i) > 16}
            while vector:
                key = max(vector)
                if key not in pivots:
                    pivots[key] = vector
                    break
                vector ^= pivots[key]
    return len(pivots)


n = 17*64**2
ordinary = full_rank()
masked = partial_rank()
assert n == 69632 and ordinary == masked == 57143
dimension = n-ordinary
assert dimension == 12489
print(f"row parameters={n}, erased crossing equations={32*32*64}")
print(f"full column rank={ordinary}, partial column rank={masked}, nullity={dimension}")
print(f"rank of joint crossing system, full or partial={n+masked}")
for m,sheets,base in [(2,1,17**2),(3,64,dimension)]:
    original = Fraction(base,sheets)
    ring = Fraction(base,2048*sheets)
    switched = Fraction(2*base-sheets,4096*sheets)
    assert ring == original/2048 and switched == (2*original-1)/4096
    print(f"m={m}, base={original}, 2048-ring={ring}, "
          f"switched={(2*base-sheets)}/{4096*sheets}={switched}")
