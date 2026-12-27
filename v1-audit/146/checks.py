"""Finite checks of the two Note 146 arguments. Python standard library only."""
from itertools import product
from fractions import Fraction as F


def threshold(n):
    # Signed counts of pairs at each total Hamming weight.
    a = [1]
    for _ in range(n):
        b = [0] * (len(a)+2)
        for i, v in enumerate(a):
            b[i] += v
            b[i+1] += 2*v
            b[i+2] -= v
        a = b
    N = 1 << n
    if n <= 7:
        counts = [0] * (2*n+1)
        for x, y in product(range(N), repeat=2):
            counts[x.bit_count()+y.bit_count()] += (-1)**(x & y).bit_count()
        assert counts == a
    assert sum(a) == N
    # The cutoff t predicts 1 at total weight >=t. Negating it is also allowed.
    signed = -sum(a)
    best = abs(signed)
    for v in a:
        signed += 2*v
        best = max(best, abs(signed))
    assert signed == N
    assert best**2 * (2*n+1)**2 >= N**3
    assert best**2 <= 4*(n+1)**2*N**3
    return F(best, 2*N*N)


print("Best equal-weight threshold advantage, including the complement")
for n in range(1, 65):
    score = threshold(n)
    if n in (1, 2, 3, 6, 12, 22, 23, 64):
        print(f"  n={n}: {score}")
assert 100**2*24**2 < 2**23
assert 100**2*23**2 >= 2**22
assert 2**259 < 3**164

# Every nonzero vector has a zero dot product with exactly one third of
# the ternary coefficient vectors. This checks one independent test.
for m in range(6):
    vectors = list(product(range(3), repeat=m))
    for v in vectors:
        passes = sum((1 - sum(x*y for x, y in zip(v, u))**2) % 3 for u in vectors)
        assert passes == (len(vectors)//3 if any(v) else len(vectors))
print("F_3 gate tests through arity 5 and the 165-test error cutoff passed.")


def rectangles(n):
    # Remove both all-zero indices. For each nonempty row set, use all
    # columns giving the requested constant value on every one of its rows.
    N = 1 << n
    maxima, counts = [], []
    for val in (0, 1):
        cols = [sum(1 << (y-1) for y in range(1, N)
                    if (x & y).bit_count() % 2 == val) for x in range(1, N)]
        counts.append(sum(c.bit_count() for c in cols))
        limits = [(1 << (N-1))-1]
        for i in range(1, 1 << (N-1)):
            limits.append(limits[i & (i-1)] & cols[(i & -i).bit_length()-1])
        maxima.append(max(i.bit_count()*v.bit_count() for i, v in enumerate(limits)))
    assert maxima == [(2**(n//2)-1)*(2**((n+1)//2)-1), N//2]
    assert counts == [(N-1)*(N//2-1), (N-1)*N//2]
    bound = 1 + min((x+y-1)//y for x, y in zip(counts, maxima))
    assert bound >= N//2
    print(f"  n={n}: largest zero/one rectangles {maxima}, gate lower bound {bound}, upper bound {N}")


print("Depth two after local preprocessing")
for n in range(2, 5):
    rectangles(n)


def layered(n, b, x, y):
    # Each node keeps its individual AND terms for both outputs, without
    # an intermediate OR gate. A parent asks whether all opposite terms fail.
    level = []
    for start in range(0, n, b):
        m = 1 << min(b, n-start)
        a, c = (x >> start) % m, (y >> start) % m
        level.append([[a == u and (u & c).bit_count() % 2 == bit
                       for u in range(m)] for bit in (0, 1)])
    depth = 1
    while len(level) > 1:
        new = []
        for start in range(0, len(level), b):
            group = level[start:start+b]
            node = [[], []]
            for pattern in product((0, 1), repeat=len(group)):
                gate = all(not term for child, bit in zip(group, pattern)
                           for term in child[1-bit])
                node[sum(pattern) % 2].append(gate)
            new.append(node)
        level = new
        depth += 1
    assert b**(depth-1) < n <= b**depth
    return any(level[0][1])


for n in range(2, 8):
    for b in (2, 3, 4):
        for x, y in product(range(1 << n), repeat=2):
            assert layered(n, b, x, y) == (x & y).bit_count() % 2
print("Layered upper construction passed for n=2..7 and block sizes 2, 3, 4.")
