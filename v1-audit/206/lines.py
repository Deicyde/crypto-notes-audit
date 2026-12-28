"""Integer-only checks for the character code and adaptive transcript bound."""
from collections import Counter
from itertools import product
from math import comb


def lines(m, b):
    labels = list(product(range(b), range(m)))
    right = [tuple(w for a in range(b) for w in ((1, t) if a == c else (0, 0)))
             for c, t in labels]
    left = [tuple(w for a in range(b) for w in ((-i, 1) if a == c else (1, 0)))
            for c, i in labels]
    n = m**(2*b)
    def dot(x, y):
        return sum(j*k for j, k in zip(x, y)) % m
    for j, direction in enumerate(left):
        assert all((dot(direction, u) == 0) == (j == l) for l, u in enumerate(right))
        for l, u in enumerate(right):
            # For composite m the nonzero differences can have smaller order.
            powers = Counter(s * dot(direction, u) % m for s in range(m))
            if j == l:
                assert powers == {0: m}
            else:
                assert len(powers) > 1 and len(set(powers.values())) == 1
                assert set(powers) == set(range(0, m, m//len(powers)))
        coord = 2*(j//m)+1
        cover = set()
        for rest in product(range(m), repeat=2*b-1):
            start = rest[:coord] + (0,) + rest[coord:]
            for s in range(m):
                v = tuple((x+s*y) % m for x, y in zip(start, direction))
                assert v[coord] == s and v not in cover
                cover.add(v)
        assert len(cover) == n
    print(f"m={m} blocks={b} k={b*m} n={n} lines per target={n//m} "
          f"paper scale={b} stronger scale={2*b}")


def adaptive():
    # m=2, b=2. Signs are known from the address, so normalize each reply
    # before branching. The second message block is zero. The target is
    # (y0+y1)/2 and each tape can choose the best output at each leaf.
    positions = list(product(range(2), repeat=4))
    n = len(positions)
    H = n//2
    assert [x[1] for x in positions].count(0) == H
    # Compress by address class for the corrupted coordinate.
    first_class = [i for i, x in enumerate(positions) if x[1] == 0]
    for h in range(H+1):
        # hist[root,child,first reply,second reply,target] counts transcripts.
        hist = [[[[[0]*3 for _ in range(2)] for _ in range(2)]
                 for _ in positions] for _ in positions]
        for mask in range(1<<H):
            if mask.bit_count() != h:
                continue
            errors = {i for j, i in enumerate(first_class) if mask>>j & 1}
            for y0, y1, z in product(range(2), repeat=3):
                reply = [z if i in errors else (y1 if v[1] else y0)
                         for i, v in enumerate(positions)]
                for i, x in enumerate(reply):
                    for j, y in enumerate(reply):
                        hist[i][j][x][y][y0+y1] += 1
        best = 0
        for root, zero, one in product(range(n), repeat=3):
            wins = sum(max(hist[root][child][x][y])
                       for x, child in enumerate((zero, one)) for y in (0, 1))
            best = max(best, wins)
        total = 8*comb(H, h)
        assert best*2*H == total*(2*H-h)
        print("h",h,"best",best,"of",total,"over",n**3,"adaptive address trees")


for modulus, blocks in [(2, 4), (3, 4), (4, 4), (6, 2)]:
    lines(modulus, blocks)
adaptive()
