"""Exact checks for the two constant words and the depth-three tree coupling."""
from fractions import Fraction as Q
from itertools import product
from math import comb

if not __debug__:
    raise RuntimeError("Run without -O or -OO. Unset PYTHONOPTIMIZE.")

A = range(4)
C = (0, 3)
PATHS = tuple(product(A, repeat=3))
Q3 = Q(3, 4)


def leaf(path, seed):
    """Seed 0 keeps clean unanimous answers, seed 1 or 2 chooses the error."""
    for c in C:
        if path.count(c) == 3:
            return c if seed == 0 else seed
        if path.count(c) == 2:
            return c
    if all(a in (1, 2) for a in path) and (2 in path or seed == 2):
        return 2
    return 1


# The position triple is common to both trees. These are the entire leaf
# tables, including paths inconsistent with a repeated read on a real word.
TABLE = tuple(tuple(leaf(path, j) for path in PATHS) for j in range(3))
assert len(set(TABLE)) == 3
assert {path for path, a, b in zip(PATHS, TABLE[1], TABLE[2]) if a != b} == {
    (0, 0, 0), (3, 3, 3), (1, 1, 1)
}


def coupled_seeds(d):
    # Pick a pair of whole deterministic trees before looking at any answer.
    pairs = [(Q3, 0, 0), (1 - Q3 - d, 1, 1), (d, 1, 2)]
    assert all(w >= 0 for w, _, _ in pairs)
    assert sum(w for w, _, _ in pairs) == 1
    assert sum(w for w, j, k in pairs if TABLE[j] != TABLE[k]) == d
    return pairs


def apply(row, pairs, side):
    # Rows are constant across all positions. Each path contributes one
    # product even when two of the sampled positions coincide.
    result = [Q(0)] * 4
    for prob, left, right in pairs:
        table = TABLE[left if side == 0 else right]
        for (i, j, k), out in zip(PATHS, table):
            result[out] += prob * row[i] * row[j] * row[k]
    assert sum(result) == sum(row)**3
    return result


def distance(u, v):
    return sum(abs(a - b) for a, b in zip(u, v))


def perturb(t):
    d = t*t / (3 + t*t)
    assert 0 <= d <= 1 - Q3
    pairs = coupled_seeds(d)
    p = [[Q(0), 1 - u, u, Q(0)] for u in (Q(0), t)]
    z = [[-a/2 for a in row] for row in p]
    tp = [apply(p[j], pairs, j) for j in (0, 1)]
    tz = [apply(z[j], pairs, j) for j in (0, 1)]
    assert distance(*p)/2 == distance(*z) == t
    # The first tree receives three 1s under its own solution. Couple each
    # fresh answer with the second tree's distribution (1-t, t).
    first = PATHS.index((1, 1, 1))
    agree = sum(w * p[1][a] * p[1][b] * p[1][c]
                for w, j, k in pairs
                for (a, b, c), out in zip(PATHS, TABLE[k])
                if out == TABLE[j][first])
    assert agree == (1-d)*(1-t)**3
    assert distance(*tp)/2 == 1 - agree
    for c in C:
        f = [Q(a == c) for a in A]
        clean = [apply(f, pairs, j) for j in (0, 1)]
        assert distance(*clean)/2 == d
        defect = [[4*dist[a] - 3*f[a] for a in A] for dist in clean]
        assert distance(*defect)/2 == 4*d
        for j in (0, 1):
            assert min(defect[j]) >= 0 and sum(defect[j]) == 1
            assert sum(abs(v) for v in z[j]) == Q(1, 2)
            for a in A:
                assert 3*p[j][a] == 2*defect[j][a] + tp[j][a]
                assert 3*(f[a]-z[j][a]) == 4*(clean[j][a]-tz[j][a])
    assert 3*t == 8*d + 1 - agree
    assert t*t == d*(3+t*t) and t*t <= 4*d


def histograms(n):
    for u in range(n+1):
        for v in range(n-u+1):
            for w in range(n-u-v+1):
                yield u, v, w, n-u-v-w


def correction():
    # Evaluate all 64 transcripts separately for each of three deterministic
    # tables. With replacement, h[i]*h[j]*h[k] counts ordered position triples
    # that yield (i,j,k) on a fixed received word with histogram h.
    checked = near = sharp = 0
    for n in range(2, 33):
        assert n**3 - (n-1)**3 <= 3*n*n  # node probability at most 3/n
        for h in histograms(n):
            counts = [[0]*4 for _ in TABLE]
            for (a, b, c), i, j, k in zip(PATHS, *TABLE):
                mass = h[a]*h[b]*h[c]
                counts[0][i] += mass
                counts[1][j] += mass
                counts[2][k] += mass
            assert all(sum(row) == n**3 for row in counts)
            for c in C:
                m = h[c]
                # Switching seed 1 to 2 never changes whether the output is c.
                assert counts[1][c] == counts[2][c]
                wins = 3*counts[0][c] + counts[1][c]
                assert wins == 3*m**3 + 12*m*m*(n-m)
                ok = wins >= 3*n**3
                assert ok == (3*m*m - m*n - n*n >= 0)
                if 16*(n-m) <= n:
                    assert ok
                    near += 1
                checked += 1
                sharp += int(ok)
    assert checked == 2*(comb(36, 4) - 5)
    print(f"n=2..32: {checked} codeword/histogram pairs, {near} within n/16 errors")
    print(f"{sharp} reach success 3/4 or higher, exactly when 3m^2 - mn - n^2 >= 0 for m clean positions")


if __name__ == "__main__":
    print(f"Coupled leaf tables: {len(PATHS)} transcripts, exactly 3 changed leaves on the exceptional seed")
    points = [Q(i, 16) for i in range(17)] + [Q(1, 1000), Q(1, 10**6)]
    for t in points:
        perturb(t)
    print(f"{len(points)} rational distances, both codewords: signed and normalized equations, tree coupling and sharp bound verified")
    correction()
