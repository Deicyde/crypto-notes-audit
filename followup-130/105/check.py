"""Check the six-step group identity in S3 and the cyclic group of order 2."""
from itertools import permutations, product


def compose(x, y):
    return tuple(x[j] for j in y)


def inverse(x):
    return tuple(x.index(i) for i in range(len(x)))


g = list(permutations(range(3)))
assert any(compose(a,b) != compose(b,a) for a,b in product(g, repeat=2))
count = 0
for first, second in product(g, repeat=2):
    f = [first, second]
    for x, y in product(g, range(2)):
        a, b = x, y
        for j in range(3):
            a = compose(a, f[b])
            b = (b + a[j]) % 2
        for j in reversed(range(3)):
            b = (b - a[j]) % 2
            a = compose(a, inverse(f[b]))
        assert (a,b) == (x,y)
        count += 1
print(f"Recovered all input pairs for {count} checks of the six-step composition.")
