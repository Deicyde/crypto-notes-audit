"""Finite checks on fixed faces and on the variance used in the truncation."""
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def walsh(values):
    out = list(values)
    bit = 1
    while bit < len(out):
        for j in range(len(out)):
            if not j & bit:
                x, y = out[j], out[j | bit]
                out[j], out[j | bit] = x+y, x-y
        bit *= 2
    return out


n = 3
N = 2**n
inputs = range(N)
sub = [[x for x in inputs if x & q == x] for q in inputs]


def inside(t, q):
    return tuple(int(all(t[x ^ y] for y in sub[q])) for x in inputs)


states = pairs = mixed = families = 0
for f in product((0, 1), repeat=N):
    z = tuple(1-v for v in f)
    stuck = {q: (inside(f, q), inside(z, q)) for q in inputs}
    for q, (A, B) in stuck.items():
        states += 1
        for r in inputs:
            pairs += 1
            assert (inside(A, r), inside(B, r)) == stuck[q | r]
            if r.bit_count() == 1:
                for D in (A, B):
                    assert 2*(sum(D)-sum(inside(D, r))) == sum(D[x] != D[x ^ r] for x in inputs)
        if not min(sum(A), sum(B)):
            continue
        if sum(A) < sum(B):
            A, B = B, A
        ahat = walsh([2*x-1 for x in A])
        for r in inputs:
            # g is the conditional expectation of 1_B after resampling r.
            # Scale by L so all terms below are integers.
            mixed += 1
            L = len(sub[r])
            g = [sum(B[x ^ y] for y in sub[r]) for x in inputs]
            bhat = walsh(g)
            assert bhat[0] == L*sum(B)
            assert sum(x*x for x in bhat[1:]) == N*sum(y*y for y in g)-bhat[0]**2
            assert sum(x*x for x in bhat[1:]) <= min(N*L**2*sum(B), N*N*L**2//4)
            # Enumerate all selections of the nonempty spectral terms.
            for J in range(1 << (N-1)):
                families += 1
                err = corr = 0
                for i in range(1, N):
                    if J & (1 << (i-1)):
                        err += ahat[i]**2
                        corr += ahat[i]*bhat[i]
                assert corr**2 <= err * N * L**2 * sum(B)
print(states, "function and face choices,", pairs, "successive face checks")
print(mixed, "positive-mass states with a resampling,", families, "spectral subfamilies")

# An exact comparison of the two Cauchy bounds on one spectral term.
A = [int(x & 1 and x != 63) for x in range(64)]
B = [int(x & 7 == 0) for x in range(64)]
a, b = F(sum(A), 64), F(sum(B), 64)
theta = a*b
err = F(walsh([2*x-1 for x in A])[2], 64)**2
corr = abs(F(walsh([2*x-1 for x in A])[2]*walsh(B)[2], 64**2))
assert corr**2 <= err*b*(1-b) <= err*b <= (theta/4)**2 < err/4
print("One term: a =", a, "b =", b, "mass =", err, "absolute contribution =", corr)
print("Squared bounds: mean", err*b, "< budget", (theta/4)**2, "< universal", err/4)

# A reachable pair of disjoint faces in the proof of Theorem 1.1.
n = 7
N = 2**n
inputs = range(N)
sub = [[x for x in inputs if x & q == x] for q in inputs]
table = [1 if x >> 5 == 0 or (x >> 5 == 1 and (x & 30) == 0)
         else (x & 1 if x >> 5 == 1 else 0) for x in inputs]
p = F(sum(table), N)
A = inside(table, 1)
B = inside([1-x for x in table], 1)
a, b = F(sum(A), N), F(sum(B), N)
eta = F(1, 4)
theta = eta**2/2
assert min(a, b) > eta
assert 1-a-b == F(15, 64) >= p*(1-p)-theta
T = 30
team_influence = 1 - F(sum(inside(A, T)), N) - F(sum(inside([1-x for x in A], T)), N)
drop = a + b - F(sum(inside(A, T)) + sum(inside(B, T)), N)
assert team_influence == F(1, 4) >= a*(1-a)-theta
assert drop == F(1, 64) < theta < a*b-theta == F(13, 128)
d = 32768
# ln 2 > 2/3 from the first term of the atanh series.
assert (d * F(2, 3) * eta**2/448)**2 >= n
assert 10**6 < eta**4 * d**2
print("First step: true mass", p, "drop", 1-a-b, "remaining", a, b)
print("Second step: influence", team_influence, "drop", drop, "required", a*b-theta)
