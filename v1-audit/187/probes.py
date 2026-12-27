"""Small exact checks of the adaptive selection bound. Python standard library."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, isqrt


def check(n, w, d):
    m, k = 2*w + 1, comb(n-1, 2)
    width = (2*w).bit_length()
    universe = (1 << m) - 1
    tests = [sum(1 << t for t in range(m) if (t >> j) & 1) for j in range(width)]
    # Each subset of possible inputs is represented by an m-bit mask.
    trees = {0, universe}
    for _ in range(d):
        trees = {(yes & b) | (no & (universe ^ b))
                 for b in tests for yes in trees for no in trees}
    cells = []
    for js in combinations(range(width), d):
        for bits in product((0, 1), repeat=d):
            mask = universe
            for j, bit in zip(js, bits):
                mask &= tests[j] if bit else universe ^ tests[j]
            cells.append(mask)
    assert len(cells) == (1 << d)*comb(width, d)
    # Histograms count targets in range. Targets outside [-w,w] are ignored.
    observed = Counter()
    for xs in product(range(-w, w+1), repeat=n-1):
        counts = [0]*m
        for x, y in combinations(xs, 2):
            if abs(x+y) <= w:
                counts[w-x-y] += 1
        observed[tuple(counts)] += 1
    norm, scale = m**(n-1), k*m*m
    assert sum(observed.values()) == norm
    means = [k * (m - abs(t-w)) for t in range(m)]  # denominator m²
    assert [sum(freq * hist[t] for hist, freq in observed.items()) * m*m
            for t in range(m)] == [norm * value for value in means]
    assert max(means) <= k*m
    variances = [0]*len(cells)
    worst_sum = 0
    for hist, freq in observed.items():
        # All errors are in units of 1/(k*m²).
        diff = [count*m*m - mean for count, mean in zip(hist, means)]

        def error(mask):
            return sum(v for i, v in enumerate(diff) if (mask >> i) & 1)

        worst = max(abs(error(a)) for a in trees)
        squares = [error(c)**2 for c in cells]
        assert worst**2 <= (1 << d)*sum(squares)
        for j, square in enumerate(squares):
            variances[j] += freq*square
        worst_sum += freq*worst
    variance = Q(max(variances), norm*scale**2)
    assert variance <= Q(2*n-5, k) <= Q(4, n-1)
    mean_worst = Q(worst_sum, norm*scale)
    assert mean_worst**2 <= Q(4*4**d*comb(width, d), n-1)
    print(f"n={n}, W={w}, d={d}: {norm} other-entry tuples, {len(trees)} adaptive sets, "
          f"{len(cells)} cylinders, max variance={variance}, mean max error={mean_worst}")


check(3, 3**3, 2)  # Source range. A single pair remains.
check(5, 4, 2)     # Small range, overlapping pairs, one entry with its top bit set.
assert 65**32 < 2*64**32
print("Conservative success bounds at T=n, rounded up to six places:")
for e in (16, 32, 64, 128, 256, 1024, 1344):
    n, d = 2**e, e//16
    width = (2*n**3).bit_length()
    assert 4**d*comb(width, d) <= 2**(5*e//8)
    # Upper bound for the square root using exact integer arithmetic.
    accuracy = n*10**12
    root = Q(isqrt(4*4**d*comb(width,d)*accuracy**2//(n-1)) + 1, accuracy)
    assert root <= Q(3, 2**(3*e//16))
    bound = (Q(3,n) + Q(1,d) + root)/12
    rounded = -((-bound*10**6)//1)
    print(f"  n = 2^{e}: <= {rounded}/1000000")
assert bound < Q(1, 1000)
