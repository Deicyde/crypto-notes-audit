"""Check the slot choice in note 184 over small prime fields. No dependencies."""
from itertools import product

def check(q):
    # M is fixed. Only the one-dimensional additive coordinate varies.
    paper, lean = [], []
    weights = (1, 1, -1) + (0,) * 8
    different = 0
    for v, w in product(range(q), repeat=2):
        head = (v, w, (v + w) % q)
        a = head + (v,) * 8
        b = head + (head[-1],) * 8
        paper.append(a)
        lean.append(b)
        assert (a != b) == (w != 0)
        different += a != b
        # For every assignment to this coordinate, both evaluations agree.
        for f in product(range(q), repeat=q):
            def value(slots):
                return sum(c * f[x] for c, x in zip(weights, slots)) % q
            assert value(a) == value(b)
    for family in (paper, lean):
        for column in zip(*family):
            assert all(column.count(x) == q for x in range(q))
    assert different == q * (q - 1)
    print(f'F_{q}: {different}/{q*q} additivity draws change the slots. '
          f'All {q**q} assignments agree for each draw. Every slot is uniform.')

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable the checks.')
    for prime in (2, 3, 5):
        check(prime)
