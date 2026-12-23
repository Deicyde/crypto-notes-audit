"""Independent finite checks for the shorter argument in Prefix.md."""
from fractions import Fraction as F
from itertools import product
from functools import lru_cache

if not __debug__:
    raise RuntimeError('Run without Python optimization.')

# Three variables. A subset of variables and a cube point each use three
# bits. A set of cube points uses eight bits.
cube = range(8)
size = int.bit_count

@lru_cache(None)
def cylinder(A, U):
    return sum(1 << x for x in cube
               if any((A >> y) & 1 and (x ^ y) & ~U == 0 for y in cube))

def derivatives(coeff):
    # Evaluate multilinear derivatives by deleting W from each term
    # containing it. Their monomials remain distinct.
    mons = [a for a in cube if coeff[a]]
    support, deg = [], []
    for W in cube:
        terms = [(a ^ W, coeff[a]) for a in mons if (a & W) == W]
        support.append(sum(1 << x for x in cube
                           if sum(c for a,c in terms if (a & x) == a)))
        deg.append(max((size(a) for a,c in terms), default=0))
    return mons, support, deg

def patterns(k,s):
    # All three variables are present in Q. Each lifetime counts
    # additional rounds, including zero, up to one past the new cap.
    tests = {}
    for life in product(range(2*s+2),repeat=3):
        masks = [sum(1<<i for i,h in enumerate(life) if h >= c)
                 for c in range(2*s+3)]
        def data(U):
            # Ranks of guesses for each W; None if that W is unavailable.
            return tuple(tuple(min(size(W & U[c]) + k*(c-1)
                                   for c in range(b+1,len(U)))
                               if (W & U[b+1]) == W else None for W in cube)
                         for b in range(s))
        # For b=0, the score uses every monomial, including ones not
        # contained in U_1. Compute its durability separately.
        def scores(U):
            return tuple(min(size(W & U[c]) + k*(c-1)
                             for c in range(1,len(U))) for W in cube)
        capped = masks[:2*s+1]+[0,0]
        assert data(masks) == data(capped) and scores(masks) == scores(capped)
        key = scores(masks), data(masks), tuple(masks[:s+1])
        tests[key] = tests.get(key,0)+1
    return tests

def audit(k):
    # Use d = 3 even for inputs of smaller degree.
    s = (3+k-1)//k
    tests = patterns(k,s)
    total = good = 0
    for rest in product((-1,0,1), repeat=7):
        mons,A,degree = derivatives((1,)+rest)
        for (dur,steps,U),count in tests.items():
            total += count
            best = max(size(a)+dur[a] for a in mons)
            winners = {dur[a] for a in mons if size(a)+dur[a] == best
                       and size(a) < dur[a]+k}
            if not winners:
                continue
            good += count
            # Check all winning durabilities, including ties. The
            # derivative tests below are the stricter paper tests.
            nums = dens = 1
            for b,limits in enumerate(steps):
                Dmax = max(v for W,v in enumerate(limits)
                           if v is not None and A[W])
                unions = {}
                guesses = winners if b==0 else range(Dmax-2*k*b+1,Dmax+1)
                for D in guesses:
                    union = 0
                    for W,v in enumerate(limits):
                        if v is None or v<D:
                            continue
                        if b and degree[W]>3*k*b:
                            break
                        union |= A[W]
                    else:
                        assert union
                        unions[D] = union
                assert winners <= unions.keys()
                if b == 0:
                    assert all(size(unions[D])*2**(k-1)>=8 for D in winners)
                else:
                    assert len(unions)<=2*k*b
                    R = U[b] ^ U[b+1]
                    assert all(previous[D] & ~cylinder(unions[D],R)==0 for D in winners)
                    n = z = 1
                    for B in unions.values():
                        v,w = size(cylinder(B,R)),size(B)
                        if v*z>n*w:
                            n,z = v,w
                    nums *= n
                    dens *= z
                previous = unions
            final = cylinder(A[0],U[s])
            assert all(previous[D] & ~final==0 for D in winners)
            # Multiply by the last expansion |final|/|A[0]|, then
            # compare the bound to |A[0]|/8 and cancel |A[0]|.
            assert size(final)*nums*2**(k-1) >= 8*dens
    assert total == 3**7 * (2*s+2)**3
    print(f'k={k}, s={s}, {total} assignments, {good} good. All prefix and terminal checks passed.')

for k in (1,2,3):
    audit(k)

def series(x):
    return x/(1-x)**2
budget = 9*series(F(1,256)) + F(17,4)*series(F(1,16))
assert budget < F(34,100)
# Alternating expansion of ln(1+1/2) truncated after its fourth term.
log_lower = sum(((-1)**(i+1)*F(1,2**i*i) for i in range(1,5)), F(0))
assert F(34,90)<log_lower
assert F(5,2)**7 < 3**6 and 7*387 < 3300
print('Loss coefficient',budget,'< 17/50. ln(3/2) >=',log_lower,'> 17/45.')
print('One-scale bound and all arithmetic checks passed.')
