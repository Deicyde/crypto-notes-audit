"""Check all two-bit assignments for Note 166. Python 3, standard library."""
from collections import Counter
from itertools import permutations, product


def layer(h, letter, i):
    if letter == 'P':
        return {1-i if i < 2 else i}
    if letter == 'R':
        return {(i+1) % h}
    if letter == 'U':
        return {i, 1} if i == 0 else {i}
    assert letter == 'D'
    return set() if i == 0 else {i}


def rows(h, code):
    # Each input row has a first bit and a source lane. Each output
    # column has a second bit and a target lane.
    return {(b, i): {(c, j) for c in range(2) for j in layer(h, code[2*b+c], i)}
            for b, i in product(range(2), range(h))}


def normalize(code):
    b, c = divmod(code.index('R'), 2)
    return ''.join(code[2*(i ^ b) + (j ^ c ^ 1)]
                   for i, j in product(range(2), repeat=2))


def certificate(h, code):
    mat = rows(h, code)
    x0, x1, y0, y1 = (0, 0), (0, 1), (1, 0), (1, 1)
    l0, l1, r0, r1 = (0, 0), (0, 1), (1, 0), (1, 1)
    choices = {
        'PRUD': {x0:r1, x1:l0, y0:l1},
        'PRDU': {x0:l1, x1:l0, y0:r1},
        'URPD': {x1:(1, 2 % h), y0:l1, y1:l0},
        'URDP': {x0:l0, x1:l1, y0:r1},
        'DRPU': {x0:r1, x1:l1, y1:l0},
        'DRUP': {x0:r1, x1:l1, y0:l0},
    }
    chosen = choices[code]
    if h >= 3 and code in ('URDP', 'DRPU', 'DRUP'):
        chosen[y0 if code == 'DRPU' else y1] = r0
    for i in range(2, h):
        if code == 'URPD':
            chosen[0, i], chosen[1, i] = (1, (i+1) % h), (0, i)
        else:
            chosen[0, i], chosen[1, i] = (0, i), (1, i)
    for row, col in chosen.items():
        assert col in mat[row]
        # A second selected entry can conflict only if its column
        # occurs here. Check directly, without a range-case shortcut.
        for other, target in chosen.items():
            if other != row:
                assert col not in mat[other] or target not in mat[row]
    assert len(chosen) in (2*h-1, 2*h)
    # Factor every pair transition through the chosen rows. A redundant
    # row need not have a single duplicate. Its union must be exact.
    for row, support in mat.items():
        via = [t for t in chosen if mat[t] <= support]
        assert set().union(*(mat[t] for t in via)) == support, (code, h, row)
    return len(chosen)


def min_cover(mat):
    """Independent Boolean rank via maximal all-one rectangles, small h."""
    supports = list(mat.values())
    intersections = set()
    for row in supports:
        row = frozenset(row)
        intersections |= {row} | {prev & row for prev in intersections}
    edges = [(r, c) for r, row in mat.items() for c in row]
    masks = {sum(1 << i for i, (r, c) in enumerate(edges)
                 if c in cols and cols <= mat[r]) for cols in intersections if cols}
    incident = [[m for m in masks if (m >> i) & 1] for i in range(len(edges))]
    memo = {0: 0}

    def search(remaining):
        if remaining not in memo:
            i = min((j for j in range(len(edges)) if (remaining >> j) & 1),
                    key=lambda j: len(incident[j]))
            memo[remaining] = 1 + min(search(remaining & ~m) for m in incident[i])
        return memo[remaining]

    return search((1 << len(edges))-1)


def main():
    codes = [''.join(code) for code in permutations('PRUD')]
    normalized = sorted(set(map(normalize, codes)))
    assert len(normalized) == 6
    for h in [*range(2, 65), 127, 256]:
        rank = {code: certificate(h, code) for code in normalized}
        by_code = {code: rank[normalize(code)] for code in codes}
        if h <= 8:
            for code in codes:
                assert min_cover(rows(h, code)) == by_code[code]
        dist = Counter(h+k for k in by_code.values())
        assert dist == ({3*h-1:24} if h == 2 else {3*h-1:12, 3*h:12})
        if h in (2, 3, 4, 8, 64, 127, 256):
            print(f'h={h} upstream={h+rank["PRUD"]} arbitrary-start minima={dict(sorted(dist.items()))}')
    print('Verified lower and upper witnesses for 6 normalized codes at h=2..64,127,256.')
    print('Independent rectangle minimization matched all 24 codes at h=2..8 (168 cases).')


if __name__ == '__main__':
    main()
