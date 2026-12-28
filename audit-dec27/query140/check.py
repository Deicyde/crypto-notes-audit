"""Exact integer and rational checks. No inputs or external packages."""
from fractions import Fraction as F
from math import comb
from pathlib import Path
from hashlib import sha256


def tree_source():
    expected = "e72006948455115e97367916a746cd2e516571aecd36dc2b32b6e0faf3845c79"
    assert sha256(Path(__file__).with_name("DecisionTree.lean").read_bytes()).hexdigest() == expected
    print("Core DecisionTree.lean matches pinned SHA-256", expected)


def direct(m, d):
    # Count the two majority labels in every prefix cell of a uniform m-cube.
    counts = [[0,0] for _ in range(1<<d)]
    for x in range(1<<m):
        counts[x % (1<<d)][2*x.bit_count()>m] += 1
    return sum(max(c) for c in counts)


def majority():
    for m in range(1, 66, 2):
        first = None
        for d in range(m+1):
            r = m-d
            peak = comb(r,r//2)
            assert (r+1)*peak**2 <= 4**r
            best = 0
            for j in range(d+1):
                yes = sum(comb(r,l) for l in range(r+1) if 2*(l+j)>m)
                no = (1<<r)-yes
                assert abs(yes-no) <= abs(2*j-d)*peak
                best += comb(d,j)*max(yes,no)
            if m<=13:
                assert best == direct(m,d)
            bias = 2*best - 2**m
            assert (r+1)*bias**2 <= d*4**m
            if 4*best >= 3*2**m:
                assert 5*d >= m+1
                if first is None:
                    first = d
        if m in (1,3,5,9,13,25,65):
            print(f"m={m}: first depth with 3/4 optimal majority accuracy = {first}")


def alphabet():
    ncases = 0
    for k in range(2,18):
        eps = F(1,2*k)
        s = (k-1).bit_length()
        delta = F(1,4*2**s)
        assert F(1,2**(s+1)) > delta
        gaps = [(F(j,k)-eps,F(j,k)+eps) for j in range(1,k)]
        assert gaps[0][0] == eps and gaps[-1][1] == 1-eps
        assert all(v==w for (_,v),(w,_) in zip(gaps,gaps[1:]))
        for j,(lo,hi) in enumerate(gaps,1):
            for m in range(1,34,2):
                for t in range(m+1):
                    p = F((m-t)*lo+t*hi,m)
                    assert p == F(j,k)+(F(t,m)-F(1,2))/k
                    # Inputs with low/high majority cannot be successful with
                    # an output on the opposite closed side of an empty gap.
                    if 2*t<m:
                        assert p+eps<hi and abs(p-lo)<=eps
                    else:
                        assert p-eps>lo and abs(p-hi)<=eps
                    ncases += 1
    print("Boundary checks on weight classes:",ncases)


def compile_test():
    margin = 2**26 * 31**3 - 58982401 * 32**3
    assert margin > 0
    print("Cross-multiplied depth slack:",margin)
    for eps in (F(1),F(1,2),F(1,4),F(1,17),F(13,146),F(1,10**6)):
        mesh = 1
        while mesh*eps < 128:
            mesh *= 2
        assert 128 <= mesh*eps < 256
        for j in range(129):
            g = F(j,128)
            y = F((mesh*g)//1,mesh)
            assert 0 <= g-y < eps/128
            for sign in (-1,1):
                p = g + sign*F(31,32)*eps
                for s in (-1,1):
                    t = p+s*eps/128
                    assert abs(t-y) <= F(126,128)*eps
                    assert abs(t-y)+eps/128 < eps
    print("Dyadic rounding and screening endpoints passed.")


tree_source()
majority()
alphabet()
compile_test()
