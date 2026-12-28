"""Exact checks for Note 209's few-block argument. Python standard library only."""
from itertools import permutations, product
from math import comb


def controls():
    # Representatives under renaming and complementing inputs and complementing output.
    n = 4
    cube = range(1 << n)
    full = (1 << n) - 1
    all_words = (1 << len(cube)) - 1
    bits = [1 << i for i in range(n)]
    transforms = []
    for perm in permutations(bits):
        row = [sum(k for i, k in enumerate(perm) if x >> i & 1) for x in cube]
        transforms.extend([[1 << (x ^ z) for x in row] for z in cube])
    seen = set()
    valid = classes = essential = endpoints = signed = 0
    for f in range(all_words + 1):
        if f in seen:
            continue
        ones = [x for x in cube if f >> x & 1]
        orbit = {sum(image[x] for x in ones) for image in transforms}
        orbit |= {all_words ^ y for y in orbit}
        seen.update(orbit)
        classes += 1
        def value(x):
            return (f >> x) & 1
        witnesses = {i: [x for x in cube if value(x) != value(x ^ i)] for i in bits}
        if not all(witnesses.values()):
            continue
        valid += 1
        essential += len(orbit)
        # Disjoint packing DP. Take all sensitive blocks, not just minimal ones.
        s = 0
        families = {}
        for x in cube:
            fam = [b for b in cube if value(x) != value(x ^ b)]
            dp = [0] * len(cube)
            for available in cube:
                dp[available] = max([0] + [1 + dp[available ^ b] for b in fam if b & available == b])
            s = max(s, dp[full])
            families[x] = fam
        for i, xs in witnesses.items():
            for x in xs:
                contexts = 0
                for y in (x, x ^ i):
                    used = i
                    for b in sorted(families[y], key=int.bit_count):
                        if not used & b:
                            assert b.bit_count() <= s
                            used |= b
                    assert used.bit_count() <= 1 + s*(s-1)
                    assert all(b & used for b in families[y])
                    contexts |= used ^ i
                assert contexts.bit_count() <= 2*s*(s-1)
                for y in cube:
                    if not (x ^ y) & contexts:
                        assert value(y) == (value(x) ^ int(bool((x ^ y) & i)))
                signed += int(value(x) != int(bool(x & i)))
                endpoints += 1
    assert (len(seen), classes, valid, essential) == (65536, 222, 208, 64594)
    print("four-bit classes", classes, "depending on all bits", valid, "labelled", essential)
    print("oriented control witnesses", endpoints, "with reversed sign", signed)


def affine_patterns():
    # All affine subspaces of F_3^4. For each target choose the best vector
    # independently, which is more permissive than one polynomial on all the data.
    m = 4
    space = list(product(range(3), repeat=m))
    add = [[space.index(tuple((x+y) % 3 for x, y in zip(a, b))) for b in space] for a in space]
    matches = [[sum(x == y for x, y in zip(v, z)) for v in space]
               for z in product(range(2), repeat=m)]
    subspaces = {frozenset({0})}
    for d in range(m+1):
        count = correct = score = 0
        new = set()
        for V in subspaces:
            assert len(V) == 3**d
            left = set(range(len(space)))
            while left:
                a = min(left)
                coset = {add[a][x] for x in V}
                if a:
                    new.add(frozenset(V | coset | {add[a][x] for x in coset}))
                left -= coset
                good = [max(row[x] for x in coset) for row in matches]
                weighted = sum(2**g for g in good)
                assert weighted <= 2**d * 3**m
                count += 1
                correct = max(correct, sum(good))
                score = max(score, weighted)
        assert count == [81,1080,1170,120,1][d]
        print("dimension", d, "ternary affine spaces", count, "max correct / 64", correct,
              "max weighted", score, "bound", 2**d * 3**m)
        subspaces = new


def affine_lookup():
    # All affine forms on the four data bits. For each of the four addresses
    # allow the best additive offset independently, even if it is not affine.
    words = list(product(range(2), repeat=4))
    best = 0
    for coeff in product(range(3), repeat=4):
        values = [sum(a*b for a, b in zip(coeff, w)) for w in words]
        score = sum(max(sum((v+c) % 3 == w[i] for w, v in zip(words, values))
                        for c in range(3)) for i in range(4))
        best = max(best, score)
    assert best == 40
    print("four addresses, affine form on data, best correct / 64", best)


def numeric():
    assert 32**13 > 8*27**13 and 32**12 < 8*27**12
    for s in range(1, 1025):
        r = (s+2)**4 - 1
        t = s-1
        assert r - (s*t)**2 - 13*(2*s-1)**2 == 10*t**3 + t**2 + 56*t + 67
    print("integer cutoff 13, color budget checked through sensitivity 1024")
    for r in range(7, 65):
        q = 2**r
        top = 2**(r*r) - 1 - r*q
        end_dim = sum(comb(r, i)*(q-1)**i for i in range(r))
        assert 13*end_dim <= 13*r*q**(r-1) < top
        if r >= 10:
            bottom = 2**((r-1)**2) - r*q
            dim = sum(comb(r, i)*(q-1)**i for i in range(r-2))
            assert 13*dim <= 13*comb(r, 3)*q**(r-3) < bottom
        if r == 7:
            print("r 7 high data count", top, "13 times address dimension", 13*end_dim)
        if r == 10:
            print("r 10 low data count", bottom, "13 times address dimension", 13*dim)
    print("address endpoints through r 64")


if __name__ == "__main__":
    controls()
    affine_patterns()
    affine_lookup()
    numeric()
