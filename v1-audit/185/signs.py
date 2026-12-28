"""Small model of the four tests with repeated slots. No floating-point operations."""
from fractions import Fraction as Q
from itertools import product
from math import comb, prod


def sign(i):
    return (-1) ** (i % 2)


def mean(values):
    values = list(values)
    return sum(values, Q(0)) / len(values)


# Locations are pairs (x,p), x in F2 and p one of the four functions F2 -> F2,
# encoded by its two truth-table bits. A corner offset is a three-bit vector.
X, P, U = range(2), range(4), range(8)
# All linear maps from a binary plane to X, with the zero map counted twice.
# Independent uniform linear map to the space of truth tables.
maps = [(a, b, a ^ b) for a, b in product(U, repeat=2)]
maps += [(a, b, a ^ b) for a, b in product(P, repeat=2)]
eta = Q(1, 5)
assert all(mean(sign((m[i] & c).bit_count()) for m in maps)
           == (eta if c == 4 else 0) for i in range(3) for c in range(1, 8))


def costs(A):
    corner = [[prod(A[u ^ v] for v in m) for u in U] for m in maps]
    F = [mean(row[u] for row in corner) for u in U]
    B = []
    failures = [Q(0), Q(0)]
    delta = beta = Q(0)
    for x in X:
        h = F[4*x:4*x+4]
        coeff = [mean(h[p]*sign((p & y).bit_count()) for p in P) for y in P]
        y = max(P, key=lambda i: abs(coeff[i]))
        beta += Q(y not in (1, 2), 2)
        delta += (1 - abs(coeff[y])) / 4
        B.extend(sign((p & y).bit_count()) * sign(coeff[y] < 0) for p in P)
        affine = mean(h[i]*h[j]*h[k]*h[i ^ j ^ k] for i,j,k in product(P, repeat=3))
        assert affine == sum(c**4 for c in coeff)
        pair = [mean(h[p] * h[p ^ a] for p in P) for a in P]
        mult = mean(pair[i & j] for i,j in product(P, repeat=2))
        # All 11 slots query x. Ten polynomial values are z, one is the
        # constant r. The sum is always r. Use both trace scalars 0 and 1.
        for r in X:
            residual = Q(0)
            for c in X:
                shifts = [2*c]*10 + [3*c*r]
                residual += sign(shifts.count(0))*prod(pair[a or 3] for a in shifts)/2
            failures[r] += (390*(1-affine) + 33*(1+pair[3]) + 88*(1-mult) + 1-residual)/4
    assert delta == mean(row[u] != B[u] for row in corner for u in U)
    R = [A[u]*B[u] for u in U]
    for i in range(3):
        corr = mean(R[u]*R[u ^ m[i]] for m in maps for u in U)
        assert 1-4*delta <= corr <= eta + (1-eta)*mean(R)**2
    bias2 = mean(mean(A[x*4:x*4+4])**2 for x in X)
    assert bias2 <= beta + 4*delta/(1-eta)
    for r in X:
        assert failures[r] >= 22 + Q(r,2) + 126*delta + Q(11,2)*beta, (A,F,B,delta,beta,r,failures)
    if delta == beta == 0:
        assert A == tuple(B)
        assert all(prod(A[u ^ v] for v in (0, *m)) == 1 for m in maps for u in U)
    return tuple(failures)


def full_constants():
    k, g = 5610, Q(1, 2**63)
    assert k*k*Q(5, 2**91) <= g
    p = Q(sum(w*comb(n,2) for n,w in
              ((1020,390),(510,33),(510,88),(5610,1))), 4*512)
    assert p == Q(58529385,512) and 16*p < 2*k*k
    assert Q(126,1024)-g >= Q(1,10)
    assert Q(11,2048)-g/8 >= Q(1,200)
    # A gadget plus a half-edge allowance for each of the two corrections.
    bound = k*(k//2+1)+2
    assert bound < k*k-1 and 2*k*k+bound < Q(8,3)*k*k
    eps = Q(1, 2**98)
    assert (1-eps/2)/(3+eps) > Q(1,4)
    assert Q(9,1)/(3+eps) > Q(8,3)
    assert (2**110-1) > 4*(2*k*k+bound)
    assert (1+Q(1,2**89))*(bound+g/8) < bound+g/2
    assert (1+Q(1,2**93))*(1+eps/2)**2*(2*k*k+bound+g/8) < 2*k*k+bound+g/2
    assert 2048*g/2 == Q(1, 2**53)
    # Mirror the cheapest placements at every actual arity, including ties.
    count = 0
    for n in (510,1020,5610):
        for rhs in (0,1):
            first = 1-rhs
            total = (n-first)//2+1

            def below(w):
                return (w+1-first)//2

            for w in range(n+1):
                assert below(w)+below(n-w)+int(w % 2 != rhs) == total
                count += 1
    print(f"actual constants: P={p}, {count} reflected weight/RHS cases")


if __name__ == '__main__':
    assert __debug__
    rows = [costs(A) for A in product((-1,1), repeat=8)]
    print(f"model: {len(rows)} sign tables, {len(maps)} maps with multiplicity")
    for i in X:
        m = min(row[i] for row in rows)
        assert m == 22+Q(i,2)
        print(f"constant residual {i}: minimum 512 times rejection={m}, "
              f"minimizers={sum(row[i]==m for row in rows)}")
    full_constants()
