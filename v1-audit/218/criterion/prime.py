"""Exclude first failures through dimension eight over F5 and check the bounds."""
from itertools import combinations, product

P = 5


def subsets(bits):
    while bits:
        bit = bits & -bits
        bits -= bit
        yield bit.bit_length() - 1


def axes_ok(rows, n):
    # Every proper nonempty k-subset must use at least 2k+1 coordinates.
    for k in range(1, min(len(rows), (n - 1)//2) + 1):
        for part in combinations(rows, k):
            s = 0
            for r in part:
                s |= r[1]
            if s.bit_count() < 2*k+1:
                return False
    return True


def planes(n):
    # Sign cube, a_i in F5. Bit v encodes vertex v with signs 2*v_i-1.
    faces = []
    for i, j in combinations(range(n), 2):
        for b in range(4):
            faces.append(sum(1 << v for v in range(1 << n)
                             if (v >> i & 1) + 2*(v >> j & 1) == b))
    count = 0
    for a in product(range(P), repeat=n):
        if next((x for x in a if x), None) != 1:
            continue
        count += P
        supp = sum((c != 0) << i for i, c in enumerate(a))
        vals = [1] + [0]*(P-1)
        for i, c in enumerate(a):
            vals = [vals[(b+c) % P] | (vals[(b-c) % P] << (1 << i)) for b in range(P)]
        for b, hit in enumerate(vals):
            if all(hit & face for face in faces):
                yield hit, supp, a, b
    assert count == P*(P**n-1)//(P-1)


def first_key(row):
    # Independent sign changes and permutations. No scaling is needed here.
    return tuple(sorted(min(c, P-c) for c in row[2])), row[3]


def second_key(first, second):
    # Permute within each group of equal first coefficients. Where the first
    # coefficient is zero, also allow independent sign changes.
    return tuple(sorted((x, y if x else min(y, P-y))
                        for x, y in zip(first[2], second[2]))), second[3]


def check(n):
    m = (n+1)//2
    full = (1 << (1 << n))-1
    rows = list(planes(n))
    if n == 3:
        assert not rows
    f_reps = {first_key(r): r for r in rows if r[0].bit_count()*m >= 1 << n}
    index = [bytearray((len(rows)+7)//8) for _ in range(1 << n)]
    for j, r in enumerate(rows):
        for v in subsets(r[0]):
            index[v][j//8] |= 1 << (j % 8)
    index = [int.from_bytes(b, 'little') for b in index]
    pairs = triples = 0
    for f in f_reps.values():
        miss = full ^ f[0]
        second = {}
        for s in rows:
            if (miss & s[0]).bit_count()*(m-1) >= miss.bit_count() and axes_ok([f,s],n):
                second[second_key(f,s)] = s
        pairs += len(second)
        for s in second.values():
            left = miss & ~s[0]
            assert left
            options = rows if m == 4 else [None]
            for t in options:
                if t:
                    if (left & t[0]).bit_count()*2 < left.bit_count():
                        continue
                    if not axes_ok([f,s,t],n):
                        continue
                    triples += 1
                rest = left & ~t[0] if t else left
                assert rest
                possible = (1 << len(rows))-1
                for v in subsets(rest):
                    possible &= index[v]
                    if not possible:
                        break
                for j in subsets(possible):
                    family = [f,s,t,rows[j]] if t else [f,s,rows[j]]
                    if axes_ok(family,n):
                        raise AssertionError(family)
    print(f'n={n} m={m} projected rows={len(rows)} first={len(f_reps)} '
          f'pairs={pairs} triples={triples} covers=0')


if __name__ == '__main__':
    from math import factorial
    for n in [3, 5, 7]:
        check(n)
    for p in (2, 3, 5):
        n = 2*p-1
        sizes = [sum(v.bit_count() % p == c for v in range(1 << n))
                 for c in range(p)]
        assert all(sizes) and sum(sizes) == 1 << n
        print(f'F{p} n={n} essential residue layers={sizes}')
    assert factorial(6) % P == factorial(7) % P == 0
    assert factorial(4) % P == 4
    print('F5 all ones: 7x7 and 6x6 permanents vanish, 4x4 permanent = 4')
