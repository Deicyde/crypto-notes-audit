"""Note 209, finding 60. Integer and rational checks for the capped lifetimes."""
from fractions import Fraction as F
from math import comb, factorial

if not __debug__:
    raise RuntimeError("Run without Python optimization.")


def status(blocks, j, k, m, capped):
    # Each block lists the lifetimes of all variables of a monomial.
    # The blocks can be realized on disjoint variable sets.
    candidates = [(0, True)]  # The nonzero constant term
    for block in blocks:
        life = tuple(min(t, m) for t in block) if capped else block
        if not life or min(life) < j:
            continue
        # All larger u have k*u >= len(life) and cannot lower this minimum.
        r = min(sum(t >= j+u+1 for t in life) + k*u
                for u in range((len(life)+k-1)//k + 1))
        candidates.append((len(life) + r, len(life) < r + k))
    # Lexicographic maximum implements "at least one good winner".
    return max(candidates)


def sharp(k, d):
    q, u = divmod(d, k)
    m = (20*d + k-1)//k
    extra = q > 0 and 2*u >= k+2
    t = k*q
    long = m+q+1
    if extra:
        # Tie at m-q before clipping. The bad monomial wins after clipping.
        r = t+2-u
        blocks = [(long,)*(t+1), (long,)*r + (m-q,)*(d-r)]
    else:
        blocks = [(long,)*d]
    assert max(map(len, blocks)) == d and 20*d <= k*m
    flips = []
    for j in range(1, m+1):
        original = status(blocks, j, k, m, False)
        capped = status(blocks, j, k, m, True)
        assert capped[0] <= original[0] and capped[1] <= original[1]
        if original[1] != capped[1]:
            flips.append((j, original, capped))
    assert [f[0] for f in flips] == list(range(m-q-int(extra)+1, m+1))
    assert 31*len(flips) <= 2*m
    return flips, m


checks = 0
for k in range(1, 21):
    for d in range(1, 3*k+1):
        sharp(k, d)
        checks += 1
print("Sharp constructions checked:", checks)
flips, m = sharp(20, 31)
assert len(flips) == 2 and m == 31
print("Sharp fraction: 2/31")
for j, before, after in flips:
    print(f"Round {j}: (score, good) {before} -> {after}")

# ln(2) = 2 sum_{i>=0} (1/3)^(2i+1)/(2i+1).
# Lower bound by two terms. For the upper bound, replace all
# denominators after the first by 3.
lo = F(2, 3) + F(2, 81)
hi = F(2, 3) + F(2, 3) * F(1, 27) / (1-F(1, 9))
assert hi == F(25, 36) < F(7, 10)
n = 2**508
theta = F(1, 2**24)
# A round j fits when n*theta**j >= cutoff.
def schedules(ell, kappa, paper, lean):
    assert 3**kappa <= 2**ell < 3**(kappa+1)
    assert 2 <= ell <= n
    assert n * theta**paper >= 2*(ell+2)*hi
    assert n * theta**(paper+1) < 2*(ell+2)*lo
    assert n * theta**lean >= 4*ell > n * theta**(lean+1)
    print(f"n=2^508, error=2^-{ell}, kappa={kappa}: paper m={paper}, Lean m={lean}")


schedules(2, 1, 21, 21)
schedules(5, 3, 21, 20)
schedules(10, 6, 20, 20)
# For kappa=1, log_2(3) <= ell < log_2(9) < 4.
assert n * theta**21 == 16 and 2*(4+2)*hi < 16
assert n * theta**22 < 1

# The multilinear coefficients for all monomials of degree <= 6 are
# forced by P(0)=1 and P(x)=0 when the Hamming weight is in [1,6].
coeff = [1]
for i in range(1, 7):
    coeff.append(-sum(comb(i, j)*coeff[j] for j in range(i)))
assert coeff == [(-1)**j for j in range(7)]
for w in range(1, 100):
    assert sum(c*comb(w, j) for j, c in enumerate(coeff)) == comb(w-1, 6)
print("Forced coefficients by degree:", coeff)
# For the final round at kappa=6, only the number of survivors and
# the number with one further round matter. Counts can be clipped at 6.
for alive in range(7):
    for long in range(alive+1):
        # All monomial sizes through 'alive' occur. For each size take
        # as many long-lived variables as possible.
        blocks = [(21,)*min(size, long) + (20,)*max(0, size-long)
                  for size in range(1, alive+1)]
        original = status(blocks, 20, 6, 20, False)
        capped = status(blocks, 20, 6, 20, True)
        assert (original[1] != capped[1]) == (alive == 6 and long > 0)
print("All 28 final-round survivor cases checked.")


def exp_lower(x, count):
    return sum(x**i / factorial(i) for i in range(count))


# Reserve five blocks of size 2^496, demanding one round-20 survivor
# in each, and demand one round-21 survivor from all remaining variables.
reserved = 2**496
x = (n-5*reserved) * theta**21
y = reserved * theta**20
assert x == F(4091, 256) and y == 2**16
failure = 1/exp_lower(x, 33) + 5/exp_lower(y, 4)
assert failure < F(2, 10**7)
print("Final-round flip probability > 99.99998% (rational bound).")
# Seven disjoint groups, each with expected weight at least 2^24.
mean = (n//8) * theta**20 / 2
assert mean == 2**24 and 7/exp_lower(mean, 2) < F(1, 10**6)
assert F(7, 4) * F(1, 1024) < F(2, 1000)
print("Support probability > 0.999999. The rare-support upper bound is < 0.002.")
