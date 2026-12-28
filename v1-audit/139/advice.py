"""Exact arithmetic for Note 139, Lemma 20.2, Step 2. Python 3.10+."""
from itertools import permutations, product
from fractions import Fraction as Q


def sign(x):
    return (-1) ** x.bit_count()


def mul(A, B):
    cols = list(zip(*B))
    return [[sum(x*y for x, y in zip(row, col)) for col in cols] for row in A]


def square(A):
    return mul(A, A)


def flag(m, cuts, pair):
    # A binary test of each block in the X basis, with optional CZ
    # phases on disjoint pairs of singleton blocks.
    D = 2**m
    ends = [0] + [i for i in range(1, m) if cuts >> (i-1) & 1] + [m]
    blocks = [(1 << j)-(1 << i) for i, j in zip(ends, ends[1:])]
    labels = [k for k in range(D) if all(sign(b & k) == 1 for b in blocks)]
    R = len(labels)
    assert R == 2**(m-len(blocks))
    if pair:
        assert R == 1

    def phase(x):
        return sign(x & (x >> 1) & 0x5555) if pair else 1

    # Integer matrix A = D P, by summing orthogonal accepted projectors.
    A = [[phase(i)*phase(j)*sum(sign(k & (i ^ j)) for k in labels)
          for j in range(D)] for i in range(D)]
    assert all(A[i][i] == R for i in range(D))
    assert square(A) == [[D*a for a in row] for row in A]
    # rho = P/R is a density. Its purity is 1/R.
    assert sum(a*a for row in A for a in row) == D*D*R
    assert all(any(A[0][j] for j in range(D) if j & (1 << k)) for k in range(m))

    # Register circuit. B = Z tensor P + X tensor (I-P).
    # Integer matrix is D B, indexed by input bit first.
    def get(i, j):
        x, u = divmod(i, D)
        y, v = divmod(j, D)
        if x != y:
            return D*(u == v)-A[u][v]
        return (-1)**x*A[u][v]

    B = [[get(i, j) for j in range(2*D)] for i in range(2*D)]
    assert square(B) == [[D*D*(i == j) for i in range(2*D)] for j in range(2*D)]
    H = [[(B[i][j]-B[i ^ D][j ^ D])//2 for j in range(2*D)] for i in range(2*D)]
    for i in range(2*D):
        for j in range(2*D):
            assert B[i][j]-B[i ^ D][j ^ D] == 2*H[i][j]
            assert H[i][j] == (A[i][j] if max(i, j) < D else
                               -A[i-D][j-D] if min(i, j) >= D else 0)
    # Repeated squaring at q = 2,4,8,16. Keep scale D.
    for _ in range(4):
        H2 = square(H)
        assert all(a % D == 0 for row in H2 for a in row)
        H = [[a//D for a in row] for row in H2]
        assert all(H[i][i] == R for i in range(2*D))
    return R


for m in range(1, 6):
    ranks = [flag(m, cuts, False) for cuts in range(1 << (m-1))]
    if m >= 2:
        assert flag(m, (1 << (m-1))-1, True) == 1
    print('advice bits', m, 'blockings', len(ranks), 'ranks', sorted(set(ranks)),
          'minimum diagonal', Q(1, 2**m))


def predictor(t, w):
    W = 2**w
    N = t*w*W
    D = 2**N
    count = 0
    for perm in product(permutations(range(W)), repeat=t):
        rows = []
        for y in range(D):
            moved = sum(((y >> (b*w*W + i*w)) % W) << (b*w*W + j*w)
                        for b in range(t) for j, i in enumerate(perm[b]))
            rows.append(sum(sign(moved & z) for z in range(D)))
        for mask in range(D):
            assert sum(v*sign(y & mask) for y, v in enumerate(rows)) == D
            count += 1
    print('t,w', t, w, 'permutation/mask pairs', count, 'correlation', Q(1, D))


for dims in [(1, 1), (2, 1), (1, 2)]:
    predictor(*dims)

X = [[0, 1], [1, 0]]
Y = [[0, -1j], [1j, 0]]
assert mul(X, Y) == [[1j, 0], [0, -1j]]
assert mul(Y, X) == [[-1j, 0], [0, 1j]]
assert square([[X[i][j]-Y[i][j] for j in range(2)] for i in range(2)]) == [[2, 0], [0, 2]]
assert all(X[i][i] == Y[i][i] == 0 for i in range(2))
print('Ordered cross terms +i and -i. Signed half-difference squared gives I/2.')
