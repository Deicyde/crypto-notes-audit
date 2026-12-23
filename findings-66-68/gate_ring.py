"""Exact checks for Gates.md. Python 3.10+, standard library only."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt

if not __debug__:
    raise RuntimeError("Do not disable assertions.")

# Coefficients of 1, sqrt(2), i, i*sqrt(2).
def elt(a=0, b=0, c=0, d=0):
    return tuple(map(Q, (a,b,c,d)))


def add(x, y):
    return tuple(a+b for a,b in zip(x,y))


def neg(x):
    return tuple(-a for a in x)


def mul(x, y):
    a,b,c,d = x
    e,f,g,h = y
    return (a*e+2*b*f-c*g-2*d*h, a*f+b*e-c*h-d*g,
            a*g+2*b*h+c*e+2*d*f, a*h+b*g+c*f+d*e)


def star(x):
    a,b,c,d = x
    return (a,b,-c,-d)


def sigma(x):
    a,b,c,d = x
    return (a,-b,c,-d)


zero, one = elt(), elt(1)


def real_ratio(x,y):
    assert x == star(x) and y == star(y)
    norm = mul(y,sigma(y))
    assert norm == elt(norm[0]) and norm[0] != 0
    return tuple(a/norm[0] for a in mul(x,sigma(y)))


def positive(x):
    """Test a+b sqrt(2) > 0 using rational comparisons."""
    a,b,c,d = x
    assert not c and not d
    if a >= 0 and b >= 0:
        return a+b > 0
    if a <= 0 and b <= 0:
        return False
    return a*a > 2*b*b if a > 0 else a*a < 2*b*b


def check_gates():
    basis = [elt(*(int(i==j) for i in range(4))) for j in range(4)]
    for x,y in product(basis, repeat=2):
        assert sigma(mul(x,y)) == mul(sigma(x),sigma(y))
        assert sigma(star(x)) == star(sigma(x)) and sigma(sigma(x)) == x
    h = elt(0,Q(1,2))
    z = elt(0,Q(1,2),0,Q(1,2))
    assert sigma(h)==neg(h) and sigma(z)==neg(z)
    phases = [one]
    for _ in range(8):
        phases.append(mul(phases[-1],z))
    assert phases[4]==neg(one) and phases[8]==one and len(set(phases[:8]))==8
    matrices = [((h,h),(h,neg(h)))] + [((one,zero),(zero,w)) for w in phases[:8]]
    for mat in matrices:
        for transform in (lambda x:x, sigma):
            cols = [tuple(map(transform,col)) for col in zip(*mat)]
            for i,j in product(range(2),repeat=2):
                inner = add(*(mul(star(a),b) for a,b in zip(cols[i],cols[j])))
                assert inner == (one if i==j else zero)
    # Numbered 0, 1 and 2 flip the last bit iff all earlier bits are true.
    for arity in (1,2,3):
        perm = [v ^ int((v>>1)==(1<<(arity-1))-1) for v in range(1<<arity)]
        assert sorted(perm) == list(range(1<<arity))
    tests = 0
    for m in range(4):
        for table in product(range(2),repeat=1<<m):
            perm = [v ^ table[v>>1] for v in range(2<<m)]
            assert all(perm[perm[v]]==v for v in range(2<<m))
            tests += 1
    print('Both embeddings preserve unitarity of H and all 8 phases.')
    print(f'NOT, CNOT, Toffoli and {tests} bit-answer tables (address lengths 0..3) are permutations.')


def thresholds(d2):
    # The first multiple of 4 with (5Y)^2 >= 9D^2 and last with (100R)^2 <= D^2.
    y = 4*(isqrt((9*d2-1)//400)+1)
    r = 4*isqrt(d2//160000)
    assert 25*(y-4)**2 < 9*d2 < 25*y*y and y*y <= d2
    assert 10000*r*r <= d2 < 10000*(r+4)**2
    return y,r


def rounded_coin(d2,y,r,t):
    """Largest j/2^t <= 2D/(2D+Y+R), by monotone integer search."""
    total = 1<<t
    def passes(j):
        return (j*(y+r))**2 <= 4*(total-j)**2*d2
    lo,hi = 0,total
    assert passes(lo) and not passes(hi)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if passes(mid):
            lo = mid
        else:
            hi = mid
    assert passes(lo) and not passes(hi)
    return Q(lo,total)


def check_lengths():
    limit = elt(Q(101,261))
    assert 101*512 > 40*261*4
    assert (261*(1<<18)-400) > 256*104400
    for k in range(2,513):
        d2 = 1<<(3*k)
        d = elt(0,isqrt(d2//2)) if k%2 else elt(isqrt(d2))
        assert mul(d,d)==elt(d2)
        y,r = thresholds(d2)
        twice = add(d,d)
        denom = add(twice,elt(y+r))
        e = real_ratio(add(d,elt(r)),denom)
        if k%2:
            # The averaged acceptance at S=-Y would exceed 1 after sigma.
            forced = real_ratio(add(d,elt(-y)),denom)
            conjugate = sigma(forced)
            assert positive(forced) and positive(add(one,neg(forced)))
            assert conjugate==real_ratio(add(d,elt(y)),add(twice,elt(-y-r)))
            assert positive(add(conjugate,neg(one)))
            if k==3:
                print(f'k=3: transformed probability at S=-Y is {conjugate[0]} + {conjugate[1]} sqrt(2) > 1.')
        else:
            D = isqrt(d2)
            assert e==elt(Q(D+r,2*D+r+y))
            den = e[0].denominator
            assert den & (den-1)
            if k<12:
                print(f'k={k}: e* = {e[0]}, not dyadic.')
            else:
                a,b = D%400,100*y-60*D
                A,B = 101*D-a,261*D+b-a
                assert A==100*(D+r) and B==100*(2*D+y+r)
                assert 0<abs(b-a)<400 and B & -B <= 256
                assert B//(B & -B)>104400>101*B-261*A==101*b+160*a>0
        # Exact signed inequalities for the ideal and rounded probabilities.
        t = 3*k+9
        unit = elt(Q(1,1<<t))
        assert positive(add(add(limit,neg(e)),neg(unit)))
        lam = real_ratio(twice,denom)
        coin = elt(rounded_coin(d2,y,r,t))
        delta = add(lam,neg(coin))
        assert not positive(neg(delta)) and positive(add(unit,neg(delta)))
        worst_yes = add(one,neg(mul(coin,real_ratio(add(d,elt(y)),twice))))
        worst_no = mul(coin,real_ratio(add(d,elt(r)),twice))
        assert positive(add(worst_yes,neg(e))) and not positive(add(worst_no,neg(e)))
        assert positive(add(limit,neg(worst_yes)))
    print('k=2..512: all parity obstructions and strict gaps > 1/(512 D^2) verified.')
    print('k=2..512: exact coin rounding with 3k+9 bits yields worst error strictly between e* and 101/261.')


if __name__ == '__main__':
    check_gates()
    check_lengths()
