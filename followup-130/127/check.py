"""Test the input/output composition convention independently of key generation."""

from itertools import permutations
from math import factorial


def compose(a, b):
    return tuple(a[x] for x in b)


def inverse(p):
    return tuple(p.index(i) for i in range(len(p)))


if not __debug__:
    raise RuntimeError("Run without -O")
for n in range(6):
    identity = tuple(range(n))
    count, distinct = 0, 0
    for p in permutations(identity):
        for g in permutations(identity):
            left, right = compose(p, g), compose(g, p)
            distinct += left != right
            for mapping, undo in [
                (p, inverse(p)),
                (left, compose(inverse(g), inverse(p))),
                (right, compose(inverse(p), inverse(g))),
            ]:
                assert compose(mapping, undo) == compose(undo, mapping) == identity
            count += 1
    assert count == factorial(n) ** 2
    print(f"N={n} ordered pairs={count}, distinguish input from output={distinct}")
p, g = (1, 0, 2), (0, 2, 1)
assert compose(p, g)[0] == 1 and compose(g, p)[0] == 2
