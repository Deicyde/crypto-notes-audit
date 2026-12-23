"""Exact synthesis check in Q[z]/(z^4+1), z = exp(i*pi/4), no external packages."""
from fractions import Fraction

zero = (0, 0, 0, 0)
one = (1, 0, 0, 0)
z = (0, 1, 0, 0)
h = (0, Fraction(1, 2), 0, Fraction(-1, 2))  # (z + z^-1)/2 = 1/sqrt(2)


def plus(a, b):
    return tuple(x+y for x, y in zip(a, b))


def times(a, b):
    v = [0]*4
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            v[(i+j) % 4] += (-1)**((i+j)//4)*x*y
    return tuple(v)


def matmul(a, b):
    return tuple(tuple(plus(times(r[0], c[0]), times(r[1], c[1]))
                       for c in zip(*b)) for r in a)


def phase(k):
    c = one
    for _ in range(k % 8):
        c = times(c, z)
    return ((one, zero), (zero, c))


def sequence(*gates):
    out = phase(0)
    for g in gates:  # chronological application
        out = matmul(g, out)
    return out


if __name__ == '__main__':
    H = ((h, h), (h, tuple(-x for x in h)))
    X = ((zero, one), (one, zero))
    I, Z = phase(0), phase(4)
    S, T, Sd, Td = map(phase, [2, 1, -2, -1])
    U = sequence(Sd, H, T, H, S)
    Ud = sequence(Sd, H, Td, H, S)
    assert sequence(Ud, U) == I
    assert sequence(H, X, H) == Z
    # The two control blocks of (I tensor U) CZ (I tensor U^dagger).
    assert sequence(Ud, H, I, H, U) == I
    assert sequence(Ud, H, X, H, U) == H
    print('Control 0 block = identity, control 1 block = H, including relative phase.')
