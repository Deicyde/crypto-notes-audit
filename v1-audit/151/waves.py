"""Finite checks of the parity projection, the filter, and two numerical bounds."""
from fractions import Fraction as Q
from math import comb

# pi/4 = atan(1/2) + atan(1/3). Upper alternating truncations.
atan_hi = lambda x: x - x**3 / 3 + x**5 / 5
assert 4 * (atan_hi(Q(1, 2)) + atan_hi(Q(1, 3))) < Q(16, 5)
assert 2 < Q(3, 2)**2
assert Q(5, 3) < Q(4, 3)**2 and Q(1, 2) < Q(3, 4)**2
var = (2 * Q(16, 5) / 128) * Q(3, 2) * (Q(4, 3) + Q(3, 4))
assert var == Q(5, 32) and var / 2 < Q(1, 12)
assert 1 - Q(1, 128)**2 < 1 - Q(1, 10**10)
assert Q(2001, 25000) < Q(1, 12)
print('variation bound', var, 'Lean window loss', Q(2001, 25000))

# Cyclic indices for both the full layer sequence and the parity projection.
freq = 0
for r in range(1, 129):
    b = r + 1
    n = 2*r
    large = 10**6 * b
    assert len({(k-r+1) % large for k in range(n+1)}) == n+1
    assert (r+1-(r-1)) % large == 2
    N = 128*b
    layers = [k for k in range(n+1) if (k-r+1) % 2 == 0]
    where = {((k-r+1)//2) % N: k for k in layers}
    assert len(where) == len(layers) and (where[0], where[1]) == (r-1, r+1)
    # Coefficients of the product of the Dirichlet kernels before division.
    a = [0]*N
    for i in range(-2*b, 2*b+1):
        for j in range(-b, b+1):
            a[(i+j) % N] += 1
    for t, v in enumerate(a):
        d = min(t, N-t)
        assert v == max(0, min(2*b+1, 3*b+1-d))
        assert (v == 2*b+1) == (d <= b)
        freq += 1
    C = comb(n, r)
    assert 2*comb(n, r-1) >= C and C*(n+1) >= 2**n
print('half-dimensions 1..128, cyclic multipliers checked', freq)

# Strict majority on 34 bits. A binomial count covers every input of each weight.
r = 17
n = 2*r
N = 128*(r+1)
assert N % 3 == 0 and (10**6*(r+1)) % 6 == 0
A = [sum(comb(n, k) for k in range(i, n+1, 6)) for i in range(6)]
H = [sum(comb(n, k) for k in range(i, n+1, 6) if k > r) for i in range(6)]
M = [max(2*H[i], 2*H[(i+3) % 6]) for i in range(6)]
q = [Q(M[i]-2*H[i], A[i]) for i in range(6)]
assert all(0 <= v <= 1 for v in q)
phi = [(2*int(k>r) + q[k % 6])/3 for k in range(n+1)]
assert all(0 <= v <= 1 and abs(v-int(k>r)) <= Q(1, 3) for k, v in enumerate(phi))
assert phi[r+1] - phi[r-1] >= Q(1, 3)
mass = [v*comb(n,k) for k,v in enumerate(phi)]
assert [3*sum(mass[i::6]) for i in range(6)] == M
# Represent a + b*z by (a,b), where z = exp(-pi*i/3) and z^2 = z-1.
Z = [(1,0), (0,1), (-1,1), (-1,0), (0,-1), (1,-1)]
def wave(sign, layers):
    return tuple(sum(mass[k] * sign**((k-r+1) % 2) * Z[(k-r+1) % 6][j]
                     for k in layers) for j in range(2))

u, v = (wave(s, range(n+1)) for s in (1, -1))
projected = wave(1, range(0, n+1, 2))
assert u == (0,0) and projected != (0,0)
assert projected == tuple((a+b)/2 for a,b in zip(u,v))
print('34-bit majority, 3 times the masses by residue', *M)
print('single wave', *u, 'projected wave', *projected)
