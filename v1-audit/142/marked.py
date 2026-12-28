"""Exact affine checks of the one-facet embedding and the square meridian."""
from fractions import Fraction as Q
from itertools import product


def chart(x):
    # The input has been divided by the chart radius.
    return tuple(Q(5+y, 25) for y in x) + (Q(5-sum(x), 25), Q(0))


vertices = list(product((-1, 1), repeat=4))
placed = [chart(p) for p in vertices]
assert len(set(placed)) == 16
for x, z in zip(vertices, placed):
    assert z[-1] == 0 and sum(z) == 1 and min(z[:-1]) > 0
    assert tuple(25*c-5 for c in z[:4]) == x
print("chart vertices", len(placed), "minimum positive coordinate", min(min(z[:-1]) for z in placed))


def trapezoid(s):
    return max(-1, min(1, 2-abs(s)))


def circle(t):
    return (trapezoid(8*t-3), trapezoid(8*t-5))


# All changes of affine formula, including the harmless kink of abs in a plateau.
cuts = {Q(0), Q(1)}
for offset in (3, 5):
    cuts.update(Q(offset+k, 8) for k in (-3, -1, 0, 1, 3))
cuts |= {1-t for t in cuts}
ts = sorted(cuts)
assert ts[0] == 0 and ts[-1] == 1
assert circle(0) == circle(1) == (-1, -1)
for t in ts:
    assert circle(1-t) == circle(t)[::-1]
for a, b in zip(ts, ts[1:]):
    assert any(x == y and abs(x) == 1 for x, y in zip(circle(a), circle(b)))


def area(f):
    return sum(f(a)[0]*f(b)[1]-f(a)[1]*f(b)[0] for a, b in zip(ts, ts[1:]))/Q(2)


before, after = area(circle), area(lambda t: circle(t)[::-1])
assert (before, after) == (4, -4)
print("affine intervals", len(ts)-1, "signed square areas", before, after)
