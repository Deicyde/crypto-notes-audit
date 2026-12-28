"""Exact reduced tests of masks, selector, view classes and probability formulas."""
from collections import defaultdict
from math import isqrt
from itertools import product
from fractions import Fraction


def check_views():
    # Two prefix bits, a separate selector and two four-bit free blocks.
    # Every row or column contains a quarter ones in this finite model.
    size = 1 << 11
    G = [((x >> 4) ^ x ^ (x >> 8)) % 4 == 0 for x in range(size)]
    checks = 0
    for chosen in range(16):
        owner = [((x >> 8) & 1) if chosen >> (x >> 9) & 1 else -1 for x in range(size)]
        F = [b >= 0 and G[x] for x,b in enumerate(owner)]
        p = chosen.bit_count()*size//4
        assert sum(F)*4 == p
        assert 4*sum(a != b for a,b in zip(G,F)) == size-p
        table = [[(x>>8,F[x],x if owner[x] == b else x & (15 if b else 240))
                  for x in range(size)] for b in range(2)]
        fibers = [defaultdict(list) for b in range(2)]
        for b in range(2):
            for x,label in enumerate(table[b]):
                fibers[b][label].append(x)
            small = sum(len(A) for A in fibers[b].values() if len(A) < 4)
            assert small == p//2
        for x in range(size):
            for y in fibers[0][table[0][x]]:
                for z in fibers[1][table[1][x]]:
                    w = x ^ y ^ z
                    assert table[0][w] == table[0][z] and table[1][w] == table[1][y]
                    checks += 1
    print(f'11-bit model masks=16 inputs per mask={size} simultaneous changes={checks}')


def check_risk():
    # Exhaust the laws, event masks, guesses and answers on four points.
    vals = list(product(range(2),repeat=4))
    tests = 0
    for q in (Fraction(1,5), Fraction(1,3), Fraction(1,2)):
        law = [q**sum(y)*(1-q)**(4-sum(y)) for y in vals]
        for B in vals:
            for H in vals:
                loss = sum(p*sum(h != (g*b) for h,g,b in zip(H,y,B)) for p,y in zip(law,vals))
                inside = sum(h*b for h,b in zip(H,B))
                outside = sum(H)-inside
                assert loss == outside + q*sum(B) + (1-2*q)*inside
                assert loss >= q*sum(B)
                tests += 1
    print(f'risk identities={tests} outcomes per identity={len(vals)}')


def margins(n):
    # Comparisons of exponents by integer arithmetic, without forming 2^n.
    K = 3 << ((1 << 18)+250)
    den = 2*10**13*K
    assert isqrt(n) >= 10**14*K and n >= 25*den**2
    assert 4*n*den >= 352*15*10**10*K*(n+4*den)
    assert den >= 20000*10**9
    m = (n+10**9-1)//10**9
    assert (n-m-1)//2 >= 2*m
    assert n >= 24*10**9*(n.bit_length()+5)
    assert n//4 >= 3*m+10
    assert n//3 + n.bit_length()+12 <= n//2
    assert (899*n-10**9)*den >= (n+2*den)*10**9
    print(f'parameter inequalities input length bits={n.bit_length()} square={isqrt(n)**2 == n}')


if __name__ == '__main__':
    check_views()
    check_risk()
    for n in [1 << 524900, (1 << 524900)+1, (1 << 524901)-1, 1 << 600000]:
        margins(n)
