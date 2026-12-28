"""Pull the target back one block at a time. No matrix products or carry tests."""
from itertools import product
from pathlib import Path
import runpy

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled.")


def inverse(word, x, y=0, alternate=True):
    if not word:
        return x - 6 - 400*y, y
    x -= 400*y
    for j, (t, a, b) in enumerate(word, 1):
        # Invert in placement order. The forward changes over n letters are
        # n alpha + 400 n (q + n beta) and 2 n beta, with q before the block.
        if j % 2:
            x, y = y, x
        y -= 12*a
        x -= t*a + 400*a*(y + 6*a)
        x += 12*b
        y -= (-36//t)*b + 400*b*(x - 6*b)
        x -= (6 if j == len(word) else 0) + ((-1)**j if alternate else 1)*400*y
        if j % 2:
            x, y = y, x
    return x, y


tested = 0
for n, bound in [(0, 1), (1, 4), (2, 4), (3, 2)]:
    lengths = range(1, bound+1)
    for word in product(product((2, 3, 6, 12, 18), lengths, lengths), repeat=n):
        for X in [-6, 0, 1, 6, 12, 18, 24]:
            v = inverse(word, X)
            expect = X == 6
            if word:
                expect = (X == 6*word[0][1] and word[-1][2] == 1
                          and all(t*a == 6*b for t, a, b in word)
                          and all(s[2] == h[1] for s, h in zip(word, word[1:])))
            assert (v[n % 2] == 0) == (v == (0, 0)) == expect, (word, X, v)
            tested += 1
print(tested, 'direct inverse tests')

word = [(6, 2, 5), (6, 2398808, 2404805), (6, 6005, 5), (3, 2, 1)]
assert inverse(word, 12, alternate=False) == (0, 0) and inverse(word, 12)[0] != 0
print('Confirmed sign control')

d = runpy.run_path(str(Path(__file__).with_name('jumps.py')))
for n in [1, 2, 3, 6, 19, 64, 127]:
    word = [(d['OPS'][op][0], a, b) for op, a, b in d['path'](n)]
    assert inverse(word, 6)[len(word) % 2] != 0
print('Confirmed negative-carry family')
