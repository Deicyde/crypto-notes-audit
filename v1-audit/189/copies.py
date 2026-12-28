"""Finite checks of the central extension and the six-coordinate quotient."""
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O")


def times(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return ((a*e+b*g) % 5, (a*f+b*h) % 5, (c*e+d*g) % 5, (c*f+d*h) % 5)


def inverse(x):
    a, b, c, d = x
    return d, -b % 5, -c % 5, a


def negative(x):
    return tuple(-a % 5 for a in x)


def project(x):
    return min(x, negative(x))


def proj_mul(x, y):
    return project(times(x, y))


I = (1, 0, 0, 1)
S = {(a, b, c, d) for a, b, c, d in product(range(5), repeat=4) if (a*d-b*c) % 5 == 1}
Q = {project(x) for x in S}
assert len(S) == 120 and len(Q) == 60 and project(I) == I
assert all(times(x, inverse(x)) == I for x in S)
assert all(times(x, y) in S and project(times(x, y)) == proj_mul(project(x), project(y))
           for x, y in product(S, repeat=2))
assert {x for x in S if times(x, x) == I} == {I, negative(I)}
centre = {x for x in Q if all(proj_mul(x, y) == proj_mul(y, x) for y in Q)}
assert centre == {I}
commutators = {project(times(inverse(times(y, x)), times(x, y))) for x, y in product(Q, repeat=2)}
assert commutators == Q
print("SL(2,5) size", len(S), "quotient size", len(Q), "centre of quotient", len(centre))
print("distinct commutator values in quotient", len(commutators))
involutions = {x for x in Q if x != I and proj_mul(x, x) == I}
assert len(involutions) == 15
lifts = {x for x in S if project(x) in involutions}
assert len(lifts) == 30 and all(times(x, x) == negative(I) for x in lifts)
g, h = (0, 4, 1, 0), (1, 1, 0, 1)
assert project(g) in involutions and proj_mul(g, h) != proj_mul(h, g)
print("noncentral involutions", len(involutions), "lifts squaring to -I", len(lifts))

# Use the Cayley table presentation of Q. The chosen lifts need not respect
# a relation outright, but the defect is always in the common central subgroup.
bad = 0
for x, y in product(Q, repeat=2):
    difference = times(times(x, y), inverse(proj_mul(x, y)))
    assert difference in (I, negative(I))
    bad += difference == negative(I)
print("of", len(Q)**2, "table equations,", bad, "have central defect -I")
assert bad > 0

# The subgroup involving the shifts and common central entries alone.
# For an additive kernel modulo m, (v,s) = v followed by translation s.
# Translation sends v_i to i+s by right conjugation.
def rotate(v, s):
    return tuple(v[(i-s) % 6] for i in range(6))


def multiply(x, y, m):
    v, s = x
    w, t = y
    return tuple((a+b) % m for a, b in zip(v, rotate(w, -s))), (s+t) % 6


def invert(x, m):
    v, s = x
    return tuple(-a % m for a in rotate(v, s)), -s % 6


def conjugate(x, y, m):
    return multiply(multiply(invert(y, m), x, m), y, m)


def reduced(x, m):
    v, s = x
    return sum(v) % m, s


zero = (0,)*6
A, B = (zero, 3), (zero, 2)
for m in (2, 3, 4, 5):
    base = tuple(product(range(m), repeat=6))
    kernel = [v for v in base if sum(v) % m == 0]
    assert len(kernel) == m**5
    assert all(sum(rotate(v, s)) % m == 0 for v in kernel for s in range(6))
    assert all(sum(x != 0 for x in v) != 1 for v in kernel)
    obstructed = 0
    for z in range(m):
        R = ((z, 0, 0, 0, 0, 0), 0)
        assert conjugate(R, A, m) == (rotate(R[0], 3), 0)
        # The source needs A to commute with B conjugated by R.
        Y = conjugate(B, R, m)
        p, q = multiply(A, Y, m), multiply(Y, A, m)
        obstructed += p != q
        assert reduced(p, m) == reduced(q, m) and reduced(Y, m) == reduced(B, m)
    assert obstructed == m-1
    print("kernel modulus", m, "quotient kills", len(kernel), "tuples, obstructed before",
          obstructed, "after 0")

# The two independent integer directions and arbitrary changes of central lift.
def heisenberg(x, y):
    a, b, c = x
    u, v, w = y
    return a+u, b+v, c+w+a*v


trials = 0
for i, j, r, s in product(range(-6, 7), repeat=4):
    x, y = (i, 0, r), (0, j, s)
    assert heisenberg(x, y)[2] - heisenberg(y, x)[2] == i*j
    assert (heisenberg(x, y) == heisenberg(y, x)) == (i*j == 0)
    trials += 1
print("Heisenberg lift comparisons", trials)
