"""Small exact checks for the average bit interpretation of sorting."""
from collections import Counter
from fractions import Fraction
from itertools import product, permutations


def shears(w):
    M = 1 << w
    for u in range(1, M):
        for v in range(M):
            if (u & v).bit_count() % 2:
                continue
            t = tuple(x ^ (u * ((v & x).bit_count() % 2)) for x in range(M))
            assert t[0] == 0 and all(t[t[x]] == x for x in range(M))
            yield t


def test_walk(w, colors):
    M = 1 << w
    transforms = list(shears(w))
    assert len(transforms) == (M - 1) * M // 2
    k = self_max = off_max = 0
    for f in product(range(colors), repeat=M-1):
        if max(f) == min(f):
            continue
        counts = Counter(tuple(f[i-1] for i in t[1:]) for t in transforms)
        self_max = max(self_max, counts.pop(f))
        off_max = max(off_max, *counts.values())
        k += 1
    assert 4*self_max <= 3*len(transforms) and off_max <= M
    print("w", w, "colors", colors, "nonconstant", k, "shears", len(transforms),
          "max self", self_max, "max other", off_max)


def fwht(a):
    b = list(a)
    step = 1
    while step < len(a):
        for i in range(0, len(a), step*2):
            for j in range(i, i+step):
                x, y = b[j], b[j+step]
                b[j], b[j+step] = x+y, x-y
        step *= 2
    return b


def symmetrize():
    # Width two, four rows and two bits per row.
    N = 256
    # The output at label l is the input word stored one slot to its
    # right (modulo four), XOR a bit of the first input word.
    # Scores include all input permutations and are in [-24,24].
    scores = [[0]*N for _ in range(8)]
    for X in range(N):
        words = [(X >> (2*j)) & 3 for j in range(4)]
        for keys in permutations(range(4)):
            z = [words[j] for j in keys]
            for i in range(8):
                err = z[(i//2+1)%4] ^ (z[0] & 1) ^ words[i//2]
                scores[i][X] += 1-2*((err >> (i%2)) & 1)
    # Apply the global word and label-zero masks in sorted order.
    avg = [[sum(s[X ^ (a*85) ^ b] for a in range(4) for b in range(4))
            for X in range(N)] for s in scores]
    for s in avg:
        for S, value in enumerate(fwht(s)):
            if S and value:
                rows = [(S >> (2*j)) & 3 for j in range(4)]
                assert rows[0] == 0 and rows[1]^rows[2]^rows[3] == 0
                assert all(len(set(rows[:i]+rows[i+1:])) > 1 for i in range(4))
    # Apply one random shear, a translation, and a column permutation.
    f = [[0]*N for _ in range(8)]
    for t in shears(2):
        for k, swap in product(range(4), range(2)):
            r = [2*(t[i//2]^k)+((i%2)^swap) for i in range(8)]
            for X in range(N):
                image = sum(((X >> i) & 1) << r[i] for i in range(8))
                for i in range(8):
                    f[i][X] += avg[r[i]][image]
    scale = 24*16*6*4*2
    beta = Fraction(sum(map(sum, scores)), 8*N*24)
    assert 0 < beta < 1
    for h in f:
        assert Fraction(sum(h), N*scale) == beta
        spec = fwht(h)
        corr = [sum(h[y]*h[x^y] for y in range(N)) for x in range(N)]
        assert fwht(corr) == [c*c for c in spec]
        assert Fraction(sum(corr), (N*scale)**2) == beta**2
        assert sum(c**4 for c in spec[1:]) <= max(c*c for c in spec[1:])*(N*scale)**2
    print("all 8 bits and 256 sorted payloads, mean sign", beta, "split", beta**2)
    # Average parity correlation over a fresh independent payload.
    for err in range(N):
        assert sum((-1)**((err & y).bit_count()) for y in range(N)) == (N if err == 0 else 0)
    print("all 256 errors tested against all 256 parity masks")


test_walk(2, 4)
test_walk(3, 3)
test_walk(4, 2)
symmetrize()
