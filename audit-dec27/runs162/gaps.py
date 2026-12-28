"""A fixed logarithmic-cost program. Every string halts with ordinary answer zero."""
from math import isqrt

code = [
    ('set',7,1), ('set',1,9), ('set',3,1), ('read',5), ('jump',5,6), ('jump',7,18),
    ('sub',5,5,7), ('jump',5,15), ('read',9), ('jump',9,11), ('jump',7,18),
    ('sub',9,9,7), ('add',3,3,3), ('add',3,3,9), ('jump',7,3),
    ('add',1,1,3), ('store',1,7), ('jump',7,2)
]


def encode(targets):
    out = []
    x = 9
    for y in targets:
        assert x < y
        for b in bin(y-x)[3:]:
            out.extend([0, int(b)])
        out.append(1)
        x = y
    return out


def primes(r):
    return [p for p in range(r//2+1, r+1)
            if all(p % i for i in range(2, isqrt(p)+1))]


if __name__ == '__main__':
    from words import run
    for r in [128, 512, 2048, 8192]:
        ps = primes(r)
        word = encode(ps)
        out, addresses, time = run(word, None, code)
        assert addresses == set(ps) | {1, 3, 5, 7, 9}
        assert out == 0
        for p in ps:
            assert len({a%p for a in addresses}) == len(addresses)
            assert run(word, p, code) == (1, addresses, time)
        assert run(word, r+1, code) == (0, addresses, time)
        print('R', r, 'bits', len(word), 'time', time, 'separating primes with false acceptance', len(ps))
