"""Exact small-universe check, using solution-set inversion rather than sampling."""
from itertools import combinations, product
from math import comb


def check(n, powers):
    v = 1 << n
    clause_count = 8 * comb(n, 3)
    allowed = [(1 << clause_count) - 1 for _ in range(v)]
    index = 0
    for support in combinations(range(n), 3):
        mask = sum(1 << i for i in support)
        for values in product((0, 1), repeat=3):
            forbidden = sum(bit << i for bit, i in zip(values, support))
            for x in range(v):
                if x & mask == forbidden:
                    allowed[x] ^= 1 << index
            index += 1
    assert index == clause_count
    choices = 7 * comb(n, 3)
    assert all(a.bit_count() == choices for a in allowed)

    def shared(h):
        return 6 * comb(n, 3) + comb(n - h, 3)

    # Keep only clauses satisfied by every assignment in the subset.
    common = [(1 << clause_count) - 1]
    for a in allowed:
        common += [mask & a for mask in common]
    assert len(common) == 1 << v
    for x, y in combinations(range(v), 2):
        h = (x ^ y).bit_count()
        assert (allowed[x] & allowed[y]).bit_count() == shared(h)

    # Determine the pointwise inequalities on every subset, including ones
    # which might not be solutions of any 3-CNF.
    labels = []
    for subset in range(1 << v):
        sol = [x for x in range(v) if subset >> x & 1]
        z, e, d, j, incomplete = len(sol), 0, 0, 0, 0
        for x, y in combinations(sol, 2):
            h = (x ^ y).bit_count()
            if h == 1:
                e += 1
            elif h == 2:
                d += 1
                bit = (x ^ y) & -(x ^ y)
                if (x ^ bit) not in sol or (y ^ bit) not in sol:
                    incomplete += 1
            else:
                j += 1
        # Recognize the whole solution set as a single coordinate face.
        face = False
        if z == 4:
            a, b, c, f = sol
            face = ((b ^ a).bit_count() == (c ^ a).bit_count() == 1 and f == a ^ b ^ c)
        edge = (z == 2 and e == 1)
        sat = int(z > 0)
        assert 0 <= d - 2*face <= incomplete + 4*comb(n, 2)*j
        assert abs(sat + e - z - face) <= d + j - 2*face
        assert abs(e - edge - 4*face) <= 2*(d + j - 2*face)
        assert 0 <= sat - (z == 1) - edge - face <= d + j - 2*face
        labels.append((sat, z, e, d, j, incomplete, int(face), int(edge), int(z == 1)))

    for m in powers:
        # Initial value for S counts ordered m-tuples satisfying all of S.
        # Superset inversion gives the number with exact solution set S.
        hist = [mask.bit_count() ** m for mask in common]
        for i in range(v):
            bit = 1 << i
            for s in range(len(hist)):
                if not s & bit:
                    hist[s] -= hist[s | bit]
        assert min(hist) >= 0 and sum(hist) == clause_count ** m
        sat, z, e, d, j, bad, face, edge, ones = [
            sum(w * row[i] for w, row in zip(hist, labels)) for i in range(9)]
        assert z == v * choices ** m
        assert 2*e == v*n*shared(1)**m
        assert 2*d == v*comb(n, 2)*shared(2)**m
        assert 2*j == v*sum(comb(n,h)*shared(h)**m for h in range(3, n+1))
        assert 2*(d-bad) == v*comb(n, 2)*(shared(2) - 2*(n-2))**m
        assert bad*shared(2) <= d*2*m*(n-2)
        assert abs(sat + e - z - face) <= d + j - 2*face
        assert abs(e - edge - 4*face) <= 2*(d + j - 2*face)
        assert 0 <= sat - ones - edge - face <= d+j-2*face
        print(f'n={n} m={m} sets={1<<v} satisfiable={sat} single={ones} edge={edge} square={face}')


check(3, [0, 7, 8, 20, 80])
check(4, [0, 7, 8, 20, 80])
