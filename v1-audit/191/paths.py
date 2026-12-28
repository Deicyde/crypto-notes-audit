"""Check integer products using the graph for a nonhalting two-state example."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt, lcm, prod

if not __debug__:
    raise RuntimeError("Assertions are required")

I = (1, 0, 0, 1)
primes = (659, 661, 673, 677)
# Three X vertices, 2*6*3 possible rule vertices (including isolated
# ones), and Down, Right, Left. The largest label needed is 41.
assert len(set(primes)) == 4
for p in primes:
    assert p > 16*41+1 and all(p % j for j in range(2, isqrt(p)+1))
P = prod(primes)
A = P**8


def mul(x, y, m=None):
    a, b, c, d = x
    e, f, g, h = y
    z = (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h)
    return z if m is None else tuple(t % m for t in z)


def power(x, n, m=None):
    acc = I
    while n:
        if n % 2:
            acc = mul(acc, x, m)
        n //= 2
        if n:
            x = mul(x, x, m)
    return acc


def clear(x):
    den = lcm(*(t.denominator for t in x))
    return tuple(int(den*t) for t in x), den


def mu(x, y):
    return prod(Q(p)**(8*(x+j*y)) for j, p in enumerate(primes, 1))


def kappa(i):
    return 2**(3-i)*P**(4+i)


def U(s):
    return 1-16*s, 16*s, -16*s, 1+16*s


def g(i, j, x, y, c):
    return Q(kappa(j), kappa(i))*mu(x, y), kappa(j)*c, 0, 1


def edge(s, t, x, y, c=0):
    phases = [0, 0, 0, 0, 1, 2, 3]
    z = mul(U(t), mul(g(phases[s], phases[t], x, y, c), U(-s)))
    z, den = clear(z)
    assert z[0]*z[3] > z[1]*z[2]
    return z, den


# State 0 decrements counter one and goes to state 1 if positive,
# otherwise halts. State 1 increments and returns to itself.
# X_start=0, X_spin=1, X_halt=2, Y_zero=3, Down=4, Right=5, Left=6.
N = 2  # input n=1
u = mul(g(3, 3, -7*N, N, -1), U(-6))[:2]
v = mul(U(0), g(0, 0, 0, N, 17))[1::2]
R, rden = clear(tuple(x*y for x in v for y in u))
assert any(R) and R[0]*R[3] == R[1]*R[2]
turn, _ = edge(0, 3, 7, -1, 16)
exit_zero, _ = edge(3, 2, -1, 5, 16)
switch1, _ = edge(2, 4, 0, 1)
down, _ = edge(4, 4, 0, -1)
switch2, _ = edge(4, 5, 0, 0)
right, rd = edge(5, 5, 1, 0)
marked, md = edge(5, 5, 1, 0, -16)
switch3, sd = edge(5, 6, 0, 0)
left, ld = edge(6, 6, -1, 0)
assert (rd, md, sd, ld) == (1, 1, 2, A)
# Positive marks after cancellation at (0,2), (7,1), (6,6).
L = 30
X = sum(A**L*mu(-x, -y) for x, y in [(0, 2), (7, 1), (6, 6)])
assert X.denominator == 1 and X > 0
X = int(X)
prefix = R
for mat in [turn, exit_zero, switch1, power(down, 7), switch2, power(right, L-6)]:
    prefix = mul(mat, prefix)
suffix = mul(R, power(left, L-7*N))


def full(extra, t, m=None):
    z = mul(extra, prefix, m)
    z = mul(switch3, z, m)
    z = mul(power(left, t, m), z, m)
    return mul(suffix, z, m)


base = full(I, 0)
C = tuple(x-y for x, y in zip(full(right, 1), full(marked, 1)))
assert any(C) and base == tuple(X*c for c in C)
print("n=1, N=2, positive initial scalar has", X.bit_length(), "bits")
print("Rank-one input, all positive inner determinants, nonzero coefficient matrix")
count = 0
for t in range(8):
    for digits in product(range(2), repeat=t):
        y = X
        extra = I
        for b in digits:
            extra = mul((right, marked)[b], extra)
            y = A*y-b
        assert y > 0 and full(extra, t) == tuple(y*c for c in C)
        count += 1
print(count, "exact sweep products checked, all nonzero")


def modular(m):
    seen = {}
    z = 1 % m
    while z not in seen:
        seen[z] = len(seen)
        z = z*A % m
    a = seen[z]
    d = len(seen)-a
    k = X % m
    t = k*d+a
    assert d > 0 and a+d <= m and t <= m*m
    block = mul(marked, power(right, d-1, m), m)
    extra = mul(power(right, a, m), power(block, k, m), m)
    assert full(extra, t, m) == (0, 0, 0, 0)
    return a, d, k, t


tests = list(range(1, 1025)) + [P**4, (2*P)**3, (6*P)**4]
answers = {m: modular(m) for m in tests}
print(len(answers), "moduli checked by multiplying the integer matrices modulo m")
for m in [16, 97, 659, 1024, P**4, (2*P)**3, (6*P)**4]:
    print(f"m={m}, (a,d,k,t)={answers[m]}")
