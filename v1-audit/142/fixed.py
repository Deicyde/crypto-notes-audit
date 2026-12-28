"""Finite checks of the unreduced test spelling and the common coset calculation."""
from itertools import permutations, product


def inv(w):
    return tuple(-i for i in reversed(w))


def bracket(x, y):
    return inv(x) + inv(y) + x + y


def mathlib(x, y):
    return x + y + inv(x) + inv(y)


def t(i):
    # Signed symbols 1, 2, 3 stand for z, alpha, and the fixed e_m.
    return (-2,)*i + (1,) + (2,)*i


def spell(w, alphabet):
    return tuple(x for a in w for x in
                 (alphabet[a-1] if a > 0 else inv(alphabet[-a-1])))


def strings():
    for n in range(4):
        p = 2*n
        u = tuple(t(i) + t(i+n) for i in range(n))
        dictionary = u + (t(p), (3,))
        letters = tuple(i for i in range(-n, n+1) if i)
        count = 0
        for length in range(6):
            for w in product(letters, repeat=length):
                test = bracket((n+2,), bracket(w, (n+1,)))
                assert len(test) == 4*length + 6
                # First rewrite each letter as a pair of involution letters;
                # a negative sign reverses and negates the pair.
                pairs = tuple((i+1, n+i+1) for i in range(n))
                expanded = spell(spell(w, pairs), tuple(t(i) for i in range(p)))
                star = mathlib(inv(expanded), inv(t(p)))
                full = mathlib((-3,), inv(star))
                assert spell(test, dictionary) == full
                assert len(full) == 4*len(expanded) + 16*n + 6
                count += 1
        print('generators', n, 'all signed strings through length 5', count)


# Affine permutations of four coordinates, with integer translations.
I = tuple(range(4))
O = (0,)*4
E = ((1, 0, 0, 0), I)


def act(p, v):
    return tuple(v[p.index(i)] for i in I)


def mul(a, b):
    t, p = a
    u, q = b
    return tuple(x+y for x, y in zip(t, act(p, u))), tuple(p[q[i]] for i in I)


def inverse(a):
    t, p = a
    q = tuple(p.index(i) for i in I)
    return tuple(-x for x in act(q, t)), q


def test(p):
    y = O, p
    return mul(mul(inverse(E), inverse(y)), mul(E, y))


def products():
    perms = tuple(permutations(I))
    image = {p: test(p) for p in perms}
    moved = 0
    for p in perms:
        v, q = image[p]
        assert q == I and v == tuple(int(p[i] == 0)-int(i == 0) for i in I)
        if p[0] != 0:
            assert mul(image[p], image[inverse((O, p))[1]])[0][0] == -2
            moved += 1
    counts = [0]*4
    for triple in product(perms, repeat=3):
        a = (O, I)
        for p in triple:
            a = mul(a, image[p])
        r = sum(p[0] != 0 for p in triple)
        assert a[0][0] == -r
        assert (a == (O, I)) == (r == 0)
        counts[r] += 1
    print('permutations moving basepoint, inverse-product test', moved)
    print('ordered triples by number moving basepoint', *counts, 'total', sum(counts))


if __name__ == '__main__':
    strings()
    products()
