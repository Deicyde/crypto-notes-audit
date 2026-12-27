"""Independent exact checks for Note 215. No numerical optimization."""
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def inverse(A):
    n = len(A)
    B = [row[:] + [F(i == j) for j in range(n)] for i, row in enumerate(A)]
    for i in range(n):
        val = B[i][i]
        assert val
        B[i] = [x / val for x in B[i]]
        for j in range(n):
            if i != j:
                B[j] = [b - B[j][i] * a for a, b in zip(B[i], B[j])]
    return [row[n:] for row in B]


def matrix_vec(A, v):
    return [sum(x * y for x, y in zip(row, v)) for row in A]


def example(m):
    C, d = 3*m-2, 2*m+1
    P = [(C+i)//4 for i in range(4)]
    R = [C-3*p for p in P]
    assert sum(P) == sum(R) == C and min(R) > 0
    # x and y are 0,1. Each record is (tail, head, copies, total conductance).
    bundles = [(0, 2+i, p, F(p)) for i, p in enumerate(P)]
    bundles += [(1, 2+i, d-p, F(r, 3)) for i, (p,r) in enumerate(zip(P,R))]
    cuts = [mask for mask in range(1, 64) if mask != 63]
    def side(S, i):
        return (S >> i) & 1
    size = {S: sum(n for i,j,n,a in bundles if side(S,i) != side(S,j)) for S in cuts}
    assert min(size.values()) == d
    assert all(size[1<<i] % 2 for i in range(6))

    # Check an actual strong modulo orientation by enumerating the counts
    # leaving x. Leaves have imbalances m,-m,-m,-m, both centers have m.
    leaves = [m, -m, -m, -m]
    found = False
    for x in product(*(range(p+1) for p in P)):
        if 2*sum(x) - C != m:
            continue
        y = [(d-b)//2 - u for b,u in zip(leaves,x)]
        if not all(0 <= v <= d-p for p,v in zip(P,y)):
            continue
        if 2*sum(y) - (4*d-C) != m:
            continue
        def out(S):
            return sum(u if side(S,i) else n-u for (i,j,n,a),u in zip(bundles, (*x,*y))
                       if side(S,i) != side(S,j))
        if all(out(S)>0 for S in cuts):
            found = True
            break
    assert found

    L = [[F(0)]*6 for _ in range(6)]
    for i,j,n,a in bundles:
        L[i][i] += a
        L[j][j] += a
        L[i][j] -= a
        L[j][i] -= a
    M = inverse([row[1:] for row in L[1:]])  # ground x
    target = F(12*m*m,C)
    gap = F(12*m*m,C**3)
    winners = []
    best_other = None
    # The leaf lower bound excludes all larger leaf magnitudes. Testing
    # y = +/-1, +/-3, +/-5 includes the nearest odd integer in every case.
    for leaf in product((-m,m), repeat=4):
        for t in (-5,-3,-1,1,3,5):
            b = [-sum(leaf)-m*t, m*t, *leaf]
            v = [F(0)] + matrix_vec(M,b[1:])
            assert matrix_vec(L,v) == b
            f = [a*(v[i]-v[j])/n for i,j,n,a in bundles]
            energy = sum(n*n*g*g/a for (i,j,n,a),g in zip(bundles,f))
            if energy == target:
                winners.append(tuple(b))
                assert sum(n*max(0,abs(g)-1) for (_,_,n,_),g in zip(bundles,f)) == 2
                assert abs(b[0]) == size[1]+2
            else:
                assert energy >= target+gap
                best_other = energy if best_other is None else min(energy,best_other)
    assert sorted(winners) == sorted((3*t,t,-t,-t,-t,-t) for t in (-m,m))

    # Compressing a chain preserves every endpoint residue. Check both
    # possible signs, including ties at the end of a residue interval.
    length = 3*d
    edges = C + length*d*sum(R)
    for r in R:
        width = d*r
        assert width >= d and F(width,length) == F(r,3)
        unit = F(m*r, C*width)
        assert unit < 1
        assert (width-r) % 2 == 0
    for j in range(-4*m,4*m+1):
        t = (j+m)%(2*m)-m
        assert (j-t)%(2*m) == 0 and abs(t) <= abs(j)
    N = max(edges, 2*edges*(m+2)**2 // gap) + 1
    N += (N+1) % 2
    assert N%2 == 1 and N>edges and F(2*edges*(m+2)**2,N)<gap
    print(f"m={m:2}  p={P}  mincut={d:2}  minimum={target}  next tested gap={best_other-target}  clique size={N}")


for m in (3,5,7,9,11,13,17,21):
    example(m)
print("All checks passed. Exactly two optimal boundaries and a separate strong orientation at each modulus.")
