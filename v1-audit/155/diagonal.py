"""Exact tests on Boolean matrices for Note 155. No external packages."""
from itertools import permutations, product
from fractions import Fraction
from math import comb
if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def masks(n):
    for p in permutations(range(n)):
        sg = (-1)**sum(b < a for i,a in enumerate(p) for b in p[i+1:])
        yield sum(1 << (i*n+j) for i,j in enumerate(p)), sg


def smallest():
    for n in range(1,5):
        monomials = list(masks(n))
        diag = sum(1 << (i*n+i) for i in range(n))
        off = [i for i in range(n*n) if not (diag >> i & 1)]
        within = set()
        for z in range(1 << len(off)):
            m = sum(1 << v for j,v in enumerate(off) if z >> j & 1)
            v = [sum(s for mask,s in monomials if mask & a == mask)
                 for y in range(1 << n)
                 for a in [m + sum(1 << (i*n+i) for i in range(n) if y >> i & 1)]]
            within.add(tuple(v))
        patterns = {tuple(bool(x) for x in v) for v in within}
        assert (len(within) == len(patterns)) == (n < 4)
        print(f"order {n}: {len(within)} determinant rows, {len(patterns)} zero patterns")
    for t in (0,1):
        B = ((1,1-t),(t,1))
        C = ((0,1),(1,0))
        X = ((0,0)+B[0],(0,0)+B[1],C[0]+(0,0),C[1]+(0,0))
        for y in product((0,1),repeat=4):
            a = sum(1 << (4*i+j) for i in range(4) for j in range(4)
                    if (y[i] if i==j else X[i][j]))
            det = sum(s for mask,s in monomials if mask&a==mask)
            assert det == -1 - y[1-t]*y[2+t] + y[0]*y[1]*y[2]*y[3]
            assert det in (-1,-2)
        assert B[0][1]*C[1][0] == 1-t
    print("Both 4 by 4 rows always nonzero, paired minor 1 and 0")


def rank(rows):
    basis = {}
    for v in rows:
        while v:
            j = v.bit_length()
            if j not in basis:
                basis[j] = v
                break
            v ^= basis[j]
    return len(basis)


def products(h):
    N = 1 << (h*h)
    available = [mask for mask,_ in masks(h)]
    good = [a for a in range(N) if any(a&m==m for m in available)]
    diagonals = []
    for t in range(1-h,h):
        cells = [(i,i+t) for i in range(h) if 0<=i+t<h]
        choices = []
        for bits in range(1<<len(cells)):
            sel = [(i,j) for ix,(i,j) in enumerate(cells) if bits>>ix&1]
            ix = sum(1 << (i*h+j) for i,j in sel)
            terms = [sum(1 << (i*h+j) for (i,_),(_,j) in zip(sel,p)) for p in permutations(sel)]
            choices.append((ix,terms))
        diagonals.append(choices)

    def evaluate(a):
        # Bit S is the parity of the product of the selected diagonal minors.
        old = 1
        for choices in diagonals:
            old = sum(old << ix for ix,terms in choices if sum(a&m==m for m in terms)%2)
        return old
    rows = list(map(evaluate,range(N)))
    assert rank(rows)==N
    assert rank(rows[a] for a in good)==len(good)
    full = rank(rows[a]&rows[b] for a,b in product(good, repeat=2))
    assert full==N
    print(f"h={h}: symmetric rank {N}, matched symmetric rank {len(good)}, "
          f"rank for independent matched halves {full}, support rank 1")


def spectral():
    # Recompute the fourth moment by exhaustive sign matrices.
    for r in (1,2,3):
        total = 0
        for v in product((-1,1),repeat=r*r):
            total += sum(sum(v[i*r+k]*v[j*r+k] for k in range(r))**2
                         for i,j in product(range(r),repeat=2))
        assert total == 2**(r*r)*(2*r**3-r**2)
    for q in (256,512,1024):
        r = q-1
        H = [sum((int((i&j).bit_count()%2) << (j-1)) for j in range(1,q)) for i in range(1,q)]
        assert all((a&b).bit_count()==(q//2 if a==b else q//4) for a in H for b in H)
        bad = Fraction(2*r**3-r**2,(3*q//8)**4)
        assert bad < Fraction(8192,81*q) < Fraction(1,2)
        assert Fraction(1,4) > Fraction(2*r,q*q) + Fraction(1,8)
        print(f"q={q}: verified Gram matrix, exceptional fraction at most {bad}")


smallest()
for h in (2,3):
    products(h)
spectral()
