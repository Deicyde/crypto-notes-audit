"""Finite independent checks for Frege.md. Only Python's standard library is needed."""
from functools import lru_cache
from itertools import product

if not __debug__:
    raise RuntimeError("Please run with Python assertions enabled.")

# Atoms are 0 (false), 1, 2, 3 and 4. Tuples encode negation or binary OR.
p, q, r, t = range(1, 5)

def neg(x):
    return (x,)

def box(x, y):
    return (neg((neg(x), 0)), neg((y, neg(y))))

def pack(h, x):
    out = x
    for j in range(h):
        out = box(out, 0 if j else x)
    return out

def project(h, x):
    a = x
    for _ in range(h):
        if not isinstance(a, tuple) or len(a) != 2:
            break
        try:
            ((u, _),), _ = a
            a, = u
        except (ValueError, TypeError):
            break
    return a if pack(h, a) == x else x

def nodes(x):
    yield x
    if isinstance(x, tuple):
        for y in x:
            yield from nodes(y)

def value(x, assignment):
    if not isinstance(x, tuple):
        return assignment[x]
    if len(x) == 1:
        return not value(x[0], assignment)
    return value(x[0], assignment) or value(x[1], assignment)

def measure(x, sign=True, normalized=False):
    """Return the kind of the top gate and the number of layers."""
    if not isinstance(x, tuple):
        return None, 0
    if len(x) == 1:
        kind, depth = measure(x[0], not sign, normalized)
        return (kind if normalized else None), depth
    kind = sign if normalized else True
    return kind, max(depth + int(k != kind) for k, depth in
                     (measure(y, sign, normalized) for y in x))

@lru_cache(None)
def forms(n):
    if n == 1:
        return (0, p, q)
    return tuple(map(neg, forms(n-1))) + tuple(
        (a, b) for i in range(1, n-1) for a in forms(i) for b in forms(n-i-1))

def tests():
    # Each entry has its conclusion first, followed by its premises.
    core = [
        (q, (p, q), (neg(p), q)), ((p, (neg(p), q)),), ((neg(0), p),),
        ((neg((p, q)), r), (neg(p), r), (neg(q), r)),
        ((neg((neg(p), q)), r), (p, r), (neg(q), r)),
    ]
    moves = [
        (((p, q), 0), p), (p, (p, 0)), ((p, q), ((0, p), q)),
        ((p, q), ((p, p), q)), (((p, q), (r, t)), ((p, (q, r)), t)),
        (((p, r), (q, t)), ((p, (q, r)), t)), (((p, q), r), (p, (q, r))),
        (((p, q), r), (q, (p, r))), (((p, r), (q, t)), (((p, q), r), t)),
    ]
    shoenfield = [
        ((neg(p), p),), ((q, p), p), (p, (p, p)), (((p, q), r), (p, (q, r))),
        ((q, r), (p, q), (neg(p), r)), (neg(0),)
    ]
    companion = core + moves + [(box(p, q), p), (p, box(p, q))]
    assert len(companion) == 16
    assert max(len(s)-1 for s in companion) == 2
    assert max(len(set(z for x in s for z in nodes(x))) for s in companion) == 10
    for rule in companion + shoenfield:
        for bits in product((False, True), repeat=4):
            env = (False,) + bits
            assert not all(value(x, env) for x in rule[1:]) or value(rule[0], env)
    print("All 14 simulation rules, both bridge rules and six Shoenfield rules passed all 16 Boolean assignments.")
    print("Largest companion schema has 10 distinct subformulas and at most two premises.")

    for h in range(17):
        lifted = [tuple(pack(h, a) for a in rule) for rule in shoenfield]
        lifted += [(pack(h, p), p), (p, pack(h, p))]
        assert len(lifted) == 8
        max_size = max(sum(1 for x in rule for _ in nodes(x)) for rule in lifted)
        assert max_size == (30*h+24 if h else 10)
    print("Eight-rule systems at h=0..16 have maximum schema size 10 at h=0 and 30h+24 otherwise.")

    count = 0
    for n in range(1, 8):
        for x in forms(n):
            for h in range(9):
                y = pack(h, x)
                assert project(h, y) == x
                assert project(h, pack(h, y)) == y
                assert sum(1 for _ in nodes(y)) == (3*n+10*h-2 if h else n)
                for mode in False, True:
                    assert measure(y, True, mode)[1] == measure(x, True, mode)[1] + 2*h
                for a, b in product((False, True), repeat=2):
                    env = (False, a, b)
                    assert value(y, env) == value(x, env)
                count += 1
    assert project(1, box(p, q)) == box(p, q)
    print(f"{count} wrapper checks passed on all formulas of size 1..7 over p, q and 0, with h=0..8.")
    print("Truth, both depth conventions, exact sizes, nested projection and rejection of a malformed wrapper all checked.")

if __name__ == '__main__':
    tests()
