"""Deterministic exact-arithmetic tests for the correction guarantee."""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import comb, prod


def den(n, q, r):
    d = min(n - r, q)
    return 1 if r in {0,n} else 1 + comb(r + d - 1, d)


def interpolation(nodes, values, at):
    """Evaluate the interpolant over the rationals by the product formula."""
    return sum(y * prod(Fraction(at-b,a-b) for b in nodes if a != b)
               for a, y in zip(nodes, values))


def rational():
    instances = promises = distinct = 0
    for n in range(2, 10):
        for q in range(1, 5):
            for r in range(1, n):
                d = min(q, n-r)
                nodes = (0,2,3,5,7,11,13,17,19)[:r+d]
                p = len(nodes)
                y = tuple(a**d for a in nodes)
                seen = set()
                for J in combinations(range(p), d):
                    x = tuple(a**d - prod(a-nodes[j] for j in J) for a in nodes)
                    assert sum(a != b for a,b in zip(x,y)) == r
                    assert all(interpolation([nodes[j] for j in J], [y[j] for j in J], a)==z
                               for a,z in zip(nodes,x))
                    seen.add(x[0])
                assert len(seen) == den(n,q,r)
                # The optimal correcting choices include one direct read.
                for i in range(p):
                    menu = [(i,)] + list(combinations((j for j in range(p) if j!=i), d))
                    assert len(menu) == den(n,q,r)
                    for E in combinations(range(n), r):
                        assert any(set(E).isdisjoint(S) for S in menu)
                        promises += 1
                distinct += len(seen)
                instances += 1
    print('Rational evaluation blocks | parameter triples', instances,
          '| distinct target answers summed over blocks', distinct,
          '| target and erasure pairs', promises)


def field5():
    F = range(5)
    C = [tuple((a*x*x+b*x+c)%5 for x in F) for a,b,c in product(F, repeat=3)]
    assert len(set(C)) == 125
    y0 = tuple(x**3 % 5 for x in F)
    possible = {w[0] for w in C if sum(a != b for a,b in zip(w,y0)) <= 2}
    assert possible == set(F)
    checks = []
    for i in F:
        menu = []
        for S in combinations([j for j in F if j != i], 3):
            table = {tuple(w[j] for j in S): w[i] for w in C}
            assert len(table) == 125
            menu.append((S,table))
        assert 1 + len(menu) == den(5,3,2)
        checks.append(menu)
    # Every linear error translates the same zero-word computation. Check all
    # actual codewords too, caching the input-output table for each target.
    outputs = {}
    for y in product(F, repeat=5):
        outputs[y] = [(y[i],) + tuple(table[tuple(y[j] for j in S)] for S,table in checks[i]) for i in F]
    worst = 5
    count = 0
    for w in C:
        for y, answers in outputs.items():
            if sum(a != b for a,b in zip(w,y)) <= 2:
                for i in F:
                    count += 1
                    worst = min(worst, answers[i].count(w[i]))
    assert worst == 1 and count == 125*5*(1+5*4+10*4**2)
    print('F5 quadratic evaluations | codewords',len(C),'| target and promised word pairs',count,
          '| worst menu success',Fraction(worst,5),'| cube target symbols',sorted(possible))


def grids():
    for k in range(2, 8):
        grid = (2*k)**(2*k)
        r = grid//8
        n = 12*r
        B = den(n,3,r)
        assert 8*r == grid and n-grid-(r+3) == 3*r-3 >= 0
        assert Fraction(1,B) <= 1 - 6*Fraction(r,grid)
        print(f'Fixed fraction 1/12 | grid dimension {k} | total length {n} | denominator {B}')



def binary():
    """Include repeated columns, zero targets and rank-deficient generators."""
    tests = packed = menus = 0
    for n in range(1, 7):
        bits = tuple(range(1<<n))
        by_size = [tuple(E for E in bits if E.bit_count() == r) for r in range(n+1)]
        # All generator-column multisets with three binary message bits.
        for cols in combinations_with_replacement(range(8), n):
            groups = [[] for _ in range(8)]
            xor = [0]*(1<<n)
            for S in bits:
                if S:
                    u = S & -S
                    xor[S] = xor[S ^ u] ^ cols[u.bit_length()-1]
                groups[xor[S]].append(S)
            for target in set(cols):
                i = 1 << cols.index(target)
                for q in (1,2,3):
                    family = [S for S in groups[target] if S.bit_count() <= q]
                    union = 0
                    for S in family:
                        if not union & S:
                            union |= S
                    for r in range(n+1):
                        tests += 1
                        if not all(any(E & S == 0 for S in family) for E in by_size[r]):
                            break
                        if target:
                            assert union.bit_count() > r
                            packed += 1
                        if r == 0 or r == n:
                            continue
                        # Minimal family away from the target. Use only maximum
                        # size error sets, since avoiding a superset suffices.
                        hard = [E for E in by_size[r] if E & i]
                        chosen = [S for S in family if not S & i and S.bit_count() <= n-r]
                        assert all(any(E & S == 0 for S in chosen) for E in hard)
                        for S in tuple(chosen):
                            rest = [T for T in chosen if T != S]
                            if all(any(E & T == 0 for T in rest) for E in hard):
                                chosen = rest
                        assert 1 + len(chosen) <= den(n,q,r)
                        assert all(any(E & S == 0 for S in chosen+[i]) for E in by_size[r])
                        menus += 1
    print('Binary generator multisets | target/query/radius tests',tests,
          '| nonzero packings',packed,'| interior menu checks',menus)


if not __debug__:
    raise RuntimeError('Run with assertions enabled')
rational()
field5()
binary()
grids()
