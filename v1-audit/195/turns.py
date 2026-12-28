"""Independent checks of the cyclic chain and its conjugates on the grid."""
from itertools import product
from random import Random


def invertible_mod_prime_power(rows, p, level):
    n = len(rows)
    modulus = p**level
    mat = [row[:] for row in rows]
    assert all(len(row) == n for row in mat)
    for j in range(n):
        i = next(i for i in range(j, n) if mat[i][j] % p)
        mat[i], mat[j] = mat[j], mat[i]
        unit = pow(mat[j][j], -1, modulus)
        mat[j] = [(unit*a) % modulus for a in mat[j]]
        for i in range(n):
            if i != j and mat[i][j]:
                t = mat[i][j]
                mat[i] = [(a-t*b) % modulus for a, b in zip(mat[i], mat[j])]
    assert mat == [[int(i == j) for i in range(n)] for j in range(n)]


def check(p, e):
    # Only addition is needed, so use tuples of prime-field coordinates.
    q = p**e
    h = p**(e//2)
    d = 2*h
    assert e % 2 == 0 and h > 2*p
    v = list(product(range(p), repeat=e))
    encode = {a: i for i, a in enumerate(v)}
    add = [[encode[tuple((s+t) % p for s, t in zip(a, b))] for a in v] for b in v]
    neg = [row.index(0) for row in add]
    rng = Random(19579+q)
    tests = 0
    for trial in range(3):
        A = set(range(d+1, q)) if not trial else set(rng.sample(range(1, q), q-d-1))
        f = [int(a in A) for a in range(q)]
        assert not f[0] and d < len(A) and sum(f) % p == p-1
        delta = [[f[add[c][a]]-f[c] for a in range(q)] for c in range(q)]
        # Taking every nonzero c gives a square matrix on nonzero labels.
        invertible_mod_prime_power([r[1:] for r in delta[1:]], p, 4)
        assert any(delta[c][a] for a in range(1, q) if not f[a] for c in range(q))
        for _ in range(2000):
            a, b, c, t = [rng.randrange(q) for _ in range(4)]
            walk = [(0,c), (1,t), (0,a), (1,b), (0,neg[a]), (1,neg[b]), (1,neg[t]), (0,neg[c])]
            loc = [0, 0]
            winding = 0
            for axis, step in walk:
                end = add[loc[axis]][step]
                if axis == 1:
                    winding += f[loc[0]]*(f[end]-f[loc[1]])
                loc[axis] = end
            assert loc == [0, 0] and winding == delta[c][a]*delta[t][b]
            # On a crossing, relabel the column by f(a) and row by 1-f(b).
            assert f[a]*f[b] + (1-f[b]) - f[a] == (1-f[a])*(1-f[b])
            tests += 1
    assert (q-1)**2 > 6*e+1
    print('q', q, 'cut', len(A), 'complement', d+1, 'walks', tests)
    print('three invertible matrices of order', q-1, 'modulo', p**4, 'tensor rank', (q-1)**2)
    print('cyclic extension character bound', 6*e+1, 'upper numerator', (d+1)**2)


check(2, 6)
check(3, 4)
