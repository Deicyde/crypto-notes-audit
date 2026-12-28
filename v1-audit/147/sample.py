"""Exact arithmetic for Note 147's selection step. Python standard library."""
from fractions import Fraction as F
from math import comb, prod

# Constants retained before the final simplifications in Section 3.3.
population = 1 - 18*F(23, 1000) - F(1, 16) - F(1, 10**5)
assert population > F(13, 25)
mean = F(7, 30) / F(13, 25)
assert mean == F(35, 78)
log2_lower = 2*(F(1, 3) + F(1, 81))
limit = F(1, 4) + mean/log2_lower
assert limit == F(187, 208) < F(9, 10)
print('candidate fraction at least', population, 'mean at most', mean)
print('ln(2) greater than', log2_lower, 'constant before subtracting 5/(4L)', limit)

m, L, k, n = 2, 6, 36, 7_200_001
B, copies = 96, 40_000
N = B * copies
assert 2**L == 32*m and k == L**2 and n >= 10**5*m*k
assert N >= n*population and N >= F(n, 2) + k and N < n
assert n % (2*k) and N % k
# Both gates have unit absolute weights on different blocks, at input zero.
# Their margins are 24 and 49/2. Entries below are scaled by 4L.
weights = [[F(i < 28) for i in range(B)],
           [F(48, 49) * (28 <= i < 56) for i in range(B)]]
for row in weights:
    assert 0 <= min(row) <= max(row) <= 1
    assert copies*sum(row)/(4*L) <= F(7*n, 30*k)
print('n, candidates, k', n, N, k, 'heavy per gate', 28*copies)

# A disjoint-support pair cannot fail together. Each tail counts subsets,
# including the first gate's equality case.
def uniform(t):
    return F(sum(comb(28*copies, j) * comb(N-28*copies, k-j)
                 for j in range(t, k+1)), comb(N, k))

# Independent uniform choices, one from each near-equal part. Coefficients
# count the tuples with a given number of hits on the indicated support.
parts = [N//k + (i < N % k) for i in range(k)]
assert sum(parts) == N and 2*k*min(parts) >= n

def stratified(g, t):
    heavy = [28*copies//k + (4*g <= i < 4*g+4) for i in range(k)]
    assert sum(heavy) == 28*copies and 2*max(heavy) <= min(parts)
    counts = [1]
    for size, h in zip(parts, heavy):
        counts = [a*(size-h)+b*h for a,b in zip(counts+[0], [0]+counts)]
    assert sum(counts) == prod(parts)
    return F(sum(counts[t:]), sum(counts))

assert uniform(24) > uniform(25) > 0
assert stratified(0, 24) > stratified(0, 25) > 0
u = uniform(24) + uniform(25)
s = stratified(0, 24) + stratified(1, 25)
assert u != s and max(u, s) < F(1, 32)
for label, value in [('uniform', u), ('stratified', s)]:
    # Outward bounds using integers only.
    lo = (10**14 * value.numerator) // value.denominator
    print(label, 'union probability times 10^14 in', (lo, lo+1))

# One representative per block of identical columns has the same
# fractional linear sums as k/N on each of all N columns.
x = [F(k, B)]*B
def potential(v):
    return sum(prod(1+a*b for a,b in zip(row, v)) for row in weights)

def endpoint(i, j, d):
    v = x.copy()
    v[i] += d
    v[j] -= d
    return v

steps = 0
assert potential(x) < 2**(4*L)
while (free := [j for j,t in enumerate(x) if 0 < t < 1]):
    i, j = free[:2]
    left, right = min(x[i], 1-x[j]), min(1-x[i], x[j])
    a, b = endpoint(i, j, -left), endpoint(i, j, right)
    A, M, D = potential(a), potential(x), potential(b)
    assert right*A + left*D <= (right+left)*M
    x = a if A <= D else b
    assert sum(x) == k and min(x) >= 0 and max(x) <= 1
    steps += 1
assert all(t in (0, 1) for t in x) and steps < B
shares = [sum(a*b for a,b in zip(row, x))/(4*L) for row in weights]
assert max(shares) < limit-F(5, 4*L)
print('rounding moves', steps, 'selected', sum(x), 'shares', *shares)
