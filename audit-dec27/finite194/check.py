"""Independent integer matrices for the two changed attaching maps in Note 194."""
from math import gcd


def determinant(matrix):
    a = [row[:] for row in matrix]
    prev, sign = 1, 1
    for k in range(len(a) - 1):
        j = next((i for i in range(k, len(a)) if a[i][k]), None)
        if j is None:
            return 0
        if j != k:
            a[j], a[k] = a[k], a[j]
            sign *= -1
        pivot = a[k][k]
        for i in range(k + 1, len(a)):
            for j in range(k + 1, len(a)):
                q, r = divmod(pivot*a[i][j] - a[i][k]*a[k][j], prev)
                assert r == 0
                a[i][j] = q
        prev = pivot
    return sign*a[-1][-1]


def nullity(matrix, p):
    a = [row[:] for row in matrix]
    n, rank = len(a), 0
    for k in range(n):
        j = next((i for i in range(rank, n) if a[i][k] % p), None)
        if j is None:
            continue
        a[rank], a[j] = a[j], a[rank]
        inv = pow(a[rank][k], -1, p)
        for i in range(rank + 1, n):
            c = a[i][k] * inv % p
            a[i] = [(x - c*y) % p for x, y in zip(a[i], a[rank])]
        rank += 1
    return n - rank


def matrix_f(r, n):
    # Apply the factors of P_r exactly r times to the first basis vector.
    identity = [1] + [0]*(n-1)
    x = identity[:]
    for _ in range(r):
        for j in range(1, r):
            x = [x[(i-j) % n] - x[i] for i in range(n)]
    c = [e - y for e, y in zip(identity, x)]
    return [[c[(i-j) % n] for j in range(n)] for i in range(n)]


for p, k in [(3,1), (2,2), (5,1), (7,1), (2,3), (3,2), (2,4), (5,2), (3,3), (2,5)]:
    q = p**k
    r = q - 1
    for n in range(1, r):
        assert matrix_f(r, n) == [[int(i == j) for j in range(n)] for i in range(n)]
    phi = sum(gcd(j, r) == 1 for j in range(r))
    matrix = matrix_f(r, r)
    assert determinant(matrix) == (1-r**r)**phi
    assert nullity(matrix, p) == phi
    print(f"q={q}: identity through {r-1} sheets, {r}-cycle determinant checked, nullity mod {p} = {phi}")


def mul(g, h):
    return tuple(g[i] for i in h)


def closure(generators):
    seen = {one}
    todo = [one]
    while todo:
        x = todo.pop()
        for g in generators:
            y = mul(g, x)
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return seen


# Eight-sheet action, from v1-audit/194/action.log. Composition acts rightmost first.
one = tuple(range(8))
a = (1,0,5,4,3,2,7,6)
b = (4,6,5,7,0,2,1,3)
u = (3,7,2,6,1,5,0,4)
v = (0,1,4,2,3,6,7,5)
t = (0,1,2,3,7,5,4,6)
assert all(tuple(sorted(g)) == one for g in (a,b,u,v,t))
uv = mul(u,v)
z = mul(uv, mul(uv,uv))
assert mul(a,mul(b,a)) == mul(b,mul(a,b))
assert mul(u,mul(v,u)) == mul(v,mul(u,v))
assert a == mul(u,b) and mul(t,a) == mul(z,t) and mul(a,a) == one
B = closure([u,v])
assert len(B) == 24 and {g for g in B if g != one and mul(g,g) == one} == {z}
assert {g[0] for g in B} == set(one)
assert all(a[i] != i for i in one)
print("Eight-sheet action: five relators, transitive B of order 24, unique involution, four a-pairs")
for p in (3,5,7,11,13,17,19,23):
    m = (p-1)//2
    matrix = [[(m+1)*(i == j) - m*(i == a[j]) for j in one] for i in one]
    assert determinant(matrix) == p**4
    assert nullity(matrix, p) == 4 and nullity(matrix, 2) == 0
    print(f"p={p}: determinant {p**4}, nullity mod p = 4, nullity mod 2 = 0")


# The characteristic-three representation, with x = y = -1, now as
# permutations of all 27 vectors. Enumerate the actual generated subgroup.
from itertools import product
points = list(product(range(3), repeat=3))
one = tuple(range(len(points)))


def permutation(matrix):
    assert determinant(matrix) % 3 == 1
    return tuple(points.index(tuple(sum(x*y for x, y in zip(row, v)) % 3
                                    for row in matrix)) for v in points)


a = permutation([[0,1,0], [1,0,0], [0,0,-1]])
b = permutation([[1,-1,0], [0,-1,0], [0,0,-1]])
u = permutation([[0,-1,0], [1,-1,0], [0,0,1]])
v = permutation([[-1,-1,0], [-2,0,0], [0,0,1]])
t = permutation([[1,-1,0], [0,0,1], [1,1,0]])
uv = mul(u,v)
z = mul(uv, mul(uv,uv))
assert mul(a,mul(b,a)) == mul(b,mul(a,b))
assert mul(u,mul(v,u)) == mul(v,mul(u,v))
assert a == mul(u,b) and mul(t,a) == mul(z,t) and mul(a,a) == one and a != one
assert len(closure([a,b,u,v,t])) == 5616
print("Regular cover: five determinant-one matrices mod 3, five relators, a nonidentity, image order 5616")
