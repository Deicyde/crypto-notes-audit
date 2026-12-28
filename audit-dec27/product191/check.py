"""Independent exact product checks on one-state machines (Python 3.9+)."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import gcd, isqrt, prod

primes = (277, 281, 283, 293)
assert all(p > 16*17+1 and all(p % d for d in range(2, isqrt(p)+1)) for p in primes)
p = prod(primes)
K = 8*p**4
b = 256*K-15
c = 272*K-16
J = p**7
I = (1, 0, 0, 1)


def mat(A, B):
    a, d, e, f = A
    g, h, i, j = B
    return a*g+d*i, a*h+d*j, e*g+f*i, e*h+f*j


def scale(d, A):
    return tuple(d*x for x in A)


def det(A):
    return A[0]*A[3]-A[1]*A[2]


def inv(A):
    return scale(Q(1, det(A)), (A[3], -A[1], -A[2], A[0]))


def U(s):
    return (1-16*s, 16*s, -16*s, 1+16*s)


def mu(x, y):
    return prod(Q(r)**(8*(x+j*y)) for j, r in enumerate(primes, start=1))


def kappa(i):
    return 2**(3-i) * p**(4+i)


def v2(q):
    def power(n):
        assert n
        return (n & -n).bit_length()-1
    return power(q.numerator)-power(q.denominator)


def check_count(A, count):
    assert all(q.denominator%2 for q in A)
    assert A[0].numerator%2 == 1 and A[1].numerator%2 == 0
    assert v2(det(A)) == count


B = (-15, -16*K, -16, -1)
Binv = inv(B)
assert det(B) == -b and gcd(b, p) == 1
# Vertex labelling: start, Left, halt, Down, Right, then operation vertices.
phase = (0, 3, 0, 1, 2)+(0,)*12


@lru_cache(None)
def letter(src, dst, dx, dy, mark):
    i, j = phase[src], phase[dst]
    assert j-i in [0, 1] and mark in [-16, 0, 16]
    g = (mu(dx, dy)*kappa(j)/kappa(i), kappa(j)*mark, 0, 1)
    raw = mat(mat(U(dst), g), U(-src))
    d = 2*b if (i, j) == (0, 1) else (2 if j>i else 1)
    A = scale(d, mat(mat(Binv, raw), B))
    check_count(A, j-i)
    assert det(A)>0
    return A


def multiply(edges):
    A = I
    for e in edges:
        A = mat(letter(*e), A)
    return A


def target(X):
    return (X, 8*c, 128, 8)


def on_line(A):
    return A[1:] == target(0)[1:]


# Each one-rule choice of increment, or either enabled branch of a
# conditional with both destinations halt, gives a genuine machine.
loops = [(-1, 2), (-1, 3), (-2, 5), (-3, 5), (-2, 10), (-3, 15)]
exits = [[v] for v in loops[:4]]+[[(-1, 5)], [(-1, 5), (-2, 10)]]


def path(op, N, x):
    Y = 5+op
    edges = [(0,0,7,-1,0)]*(N-1)+[(0,Y,7,-1,16)]
    dx, dy = loops[op]
    k = (7*N-1)//(-dx)
    end, = [(a,d) for a,d in exits[op] if 7*N+k*dx+a == 0]
    height = k*dy+end[1]
    edges += [(Y,Y,dx,dy,0)]*k+[(Y,2,*end,16),(2,3,0,1,0)]
    edges += [(3,3,0,-1,-16 if z in (height,N) else 0) for z in range(height,-1,-1)]
    edges += [(3,4,0,0,0)]
    far = max(7*N, x)
    edges += [(4,4,1,0,-16 if z == 7*N else 0) for z in range(1,far+1)]
    return edges+[(4,1,0,0,0)]+[(1,1,-1,0,0)]*(far-x)


tests = integral = broken = 0
used = set()
for N in range(1, 5):
    for op in [0, 1, 2 if N%2 == 0 else 4, 3 if N%3 == 0 else 5]:
        used.add(op)
        for x in [4*N-1, 4*N, 7*N, 7*N+1]:
            y = mu(x, -N)
            X = 128*c+p**3*b**2*y
            A = multiply(path(op, N, x))
            assert A == target(X)
            assert mat(B,A) == scale(8*b,mat(mat(U(1),(J*y/K,-16*J*y,0,1)),B))
            assert (X.denominator == 1) == (x>=4*N)
            if X.denominator == 1:
                assert all(a>0 for a in A) and gcd(*(a.numerator for a in A)) == 1
                integral += 1
            check_count(A, 3)
            tests += 1
        edges = path(op, N, 4*N)
        idx = edges.index((4,4,1,0,-16))
        missed = edges.copy()
        missed[idx] = (4,4,1,0,0)
        disconnected = edges[:idx]+[(1,1,-1,0,0)]+edges[idx:]
        for bad in (missed, disconnected):
            A = multiply(bad)
            check_count(A, 3)
            assert not on_line(A)
            broken += 1

assert used == set(range(6))
print('primes', primes, 'basis determinant', det(B))
print('six operations, paths', tests, 'primitive integral', integral, 'nonintegral', tests-integral)
print('three-switch negative controls outside the line', broken)
letters = sorted(set(path(0, 2, 8)))
assert len(letters) == 12
words = 0
for length in range(4):
    for w in product(letters, repeat=length):
        A = multiply(w)
        check_count(A, sum(phase[q]-phase[s] for s,q,*_ in w))
        assert not on_line(A)
        words += 1
print('increment-one alphabet', len(letters), 'words of length 0 through 3 outside the line', words)


def act(A, v):
    return A[0]*v[0]+A[1]*v[1], A[2]*v[0]+A[3]*v[1]


def raw(e):
    src, dst, dx, dy, mark = e
    i, j = phase[src], phase[dst]
    g = (mu(dx, dy)*kappa(j)/kappa(i), kappa(j)*mark, 0, 1)
    return mat(mat(U(dst), g), U(-src))


separations = 0
for op in range(6):
    for ex in exits[op]:
        last = 0
        for a in range(1, 10):
            edges = [(0,0,7,-1,0)]*(a-1) + [(0,5+op,7,-1,16),(5+op,2,*ex,16),
                                            (2,3,0,1,0),(3,4,0,0,0),(4,1,0,0,0)]
            W = I
            y = 17
            for e in edges:
                W = mat(raw(e), W)
                y = mu(*e[2:4])*y+e[4]
            assert y.denominator == 1 and y % 2 == 1 and y > last
            last = y
            for j, r in enumerate(primes, start=1):
                assert y.numerator % r**(8*j) == 0 and y.numerator % r**(8*j+1) != 0
            T = mat(U(1), (J*y/K,-16*J*y,0,1))
            assert W != T and act(W, (17*K,1)) == act(T, (17*K,1))
            R = target(128*c+p**3*b*b*y)
            z = (K,-c-1)
            A = multiply(edges)
            assert A != R and act(A, z) == act(R, z)
            separations += 1
print('off-sequence vector matches with incompatible target valuations, both alphabets', separations)
