"""Exact checks at the dimension bound of Note 147, Theorem 1.2."""
from fractions import Fraction as Q
from math import isqrt

m, k, L = 2, 37, 6
n = 10**5 * m * k
assert 2**L == 32*m and k >= L*L
r0 = (n+16*m-1)//(16*m)
r = []
while (size := r0 << len(r)) <= n:
    r.append(size)


def power(size):
    # ceil(600 k sqrt(size / n)) + 160 L, using only integers
    num = (600*k)**2 * size
    root = isqrt((num-1)//n) + 1
    assert (root-1)**2 * n < num <= root**2 * n
    return root + 160 * L


u = list(map(power, r))
a = r[3]
D = m * sum(u)
assert a == 1_850_000 and a % 2 == 0 and u[3] == 12060
assert all(r[j] > a for j in range(4, len(r)))
assert u[3] == max(u[:4])
print('n m k L', n, m, k, L)
print('batches', *r)
print('powers', *u, 'total degree', D)

# If a dial is bought with nonzero scale, its whole batch has |w|=1.
# For every possible allocation, bound its total weight relative to all off.
b = Q(u[3], 20)
cut = 8192
forced = 32772
assert b == 603 and forced <= a and (a-forced) % 2 == 0
assert Q(forced, 2)-Q(3, 2) >= 2*cut
assert 2*((cut+2)**2 + b*b) < (2*cut)**2
assert D > forced+1
factor = 1+(b/cut)**2
assert factor <= Q(65, 64) and factor**2 < 2 and min(u) > 2
print('maximum scale', b, 'near mass ratio below 2^', forced+1-D)

# Complement the negatively weighted bits. The signed sum s then runs over
# every integer from -a/2 to a/2. Gate thresholds before lowering are 0, 2.
# A level j is bad exactly when r[j] <= a and 20 * twice-margin <= u[j].
# Checking the largest eligible power is equivalent to checking all levels.
def heavy_count(twice, j):
    return a if 20*twice <= u[j] else 0


def good(twice):
    return 20*twice > max_eligible


max_eligible = max(power for size, power in zip(r, u) if size <= a)
assert max_eligible == u[3]
for s, g in ((-302, 0), (303, 1)):
    for h in (0, 1):
        twice = abs(2*s+1-4*h)
        bad = [j for j in range(len(r)) if heavy_count(twice, j) >= r[j]]
        assert bad == ([3] if h == g else [])
        if bad:
            assert 20*twice == u[3] and heavy_count(twice, 3) == r[3]

mins = [n, n]
attained = [[], []]
total = 0
for s in range(-a//2, a//2+1):
    z = 2*s+1
    assert (z > 0) == (s >= 0) and (z-4 > 0) == (s >= 2)
    d = abs(z), abs(z-4)
    ok = good(d[0]) and good(d[1])
    assert ok == (s <= -303 or s >= 304)
    if not ok:
        continue
    total += 1
    for h in (0, 1):
        if d[h] < mins[h]:
            mins[h] = d[h]
            attained[h] = []
        if d[h] == mins[h]:
            attained[h].append(s)
assert mins == [605, 605] and attained == [[-303], [304]]
print('signed sums', a+1, 'good sums', total, 'minimizers', *attained)

# Opposite tie orders delete disjoint blocks of size r0.
left = a-2*r0
count = n-2*r0
assert left >= 0 and 2*count >= n+2*k
worst = Q(2, min(mins))
assert worst < Q(1, 4*L) and left*worst < Q(n, 4*k)
assert k*worst < 1
print('candidates', count, 'nonzero', left, 'maximum sum on k bits', k*worst)
