"""Note 157. Independent finite tests, Python 3.10+, no dependencies."""
from collections import deque
from fractions import Fraction
from math import isqrt


def search(mask, threshold):
    # mask is the truth table for a predicate on numbers 0,...,15.
    # threshold=True asks if any feasible number is at least the candidate.
    if not mask:
        return None
    value = 0
    for bit in reversed(range(4)):
        candidate = value | (1 << bit)
        eligible = mask >> candidate
        yes = bool(eligible) if threshold else bool(eligible & 1)
        if yes:
            value = candidate
    return value


naive_errors = 0
for mask in range(1 << 16):
    best = mask.bit_length()-1 if mask else None
    assert search(mask, True) == best
    naive_errors += search(mask, False) != best
print(f'4-bit predicates: 65536, threshold search errors: 0, point search errors: {naive_errors}')


def rank(M, n):
    basis = [0] * n
    for i in range(n):
        v = (M >> (i*n)) & ((1 << n)-1)
        while v:
            j = v.bit_length()-1
            if not basis[j]:
                basis[j] = v
                break
            v ^= basis[j]
    return sum(x != 0 for x in basis)


def distance(ranks, q, n):
    # Multi-source BFS in the n^2-cube from every matrix of rank at most q.
    queue = deque(i for i,r in enumerate(ranks) if r <= q)
    d = [0 if r <= q else -1 for r in ranks]
    flips = [1 << j for j in range(n*n)]
    while queue:
        x = queue.popleft()
        for bit in flips:
            y = x ^ bit
            if d[y] < 0:
                d[y] = d[x]+1
                queue.append(y)
    return d


def check(n, levels):
    matrices = range(1 << (n*n))
    ranks = [rank(M,n) for M in matrices]
    distances = [distance(ranks,q,n) for q in range(n)]
    lines = [sum(1 << (i*n+j) for i in range(n)) for j in range(n)]
    lines += [((1 << n)-1) << (i*n) for i in range(n)]
    for s in levels:
        sparse = [S for S in matrices if all((S & line).bit_count() <= s for line in lines)]
        comparisons = tight = 0
        for M in matrices:
            m = min(ranks[M ^ S] for S in sparse)
            # R=m-1 gives the strongest bound for all R with no decomposition.
            for q in range(m):
                lower = (m-q)*(s+1)
                cost = distances[q][M]
                assert cost >= lower
                comparisons += 1
                tight += cost == lower
        print(f'GF(2) n={n} s={s}: matrices={len(matrices)} sparse={len(sparse)} '
              f'checks={comparisons} equalities={tight}')


check(3, range(4))
check(4, [1])


def pad_bounds(n,c,lam):
    nu = 33*((n.bit_length()-1)//33)
    N = 1 << nu
    R = N//c//2
    s = (1 << (nu//33))//2
    q = int(lam*n / ((1 << 34)*c))
    lower = (R-q+1)*(s+1)
    assert N <= n < (N << 33) and q <= R
    # Raise the positive quantities to power 33 to avoid rounding.
    assert (lower*(1 << 36)*c*lam.denominator)**33 > (
        (lam.denominator-lam.numerator)**33 * n**34)


cases = 0
for j in [1,2,3,10,33,100]:
    for n in [(1 << (33*j))+delta for delta in [-1,0,1]]:
        for c in [1,3,16,123456789]:
            for lam in [Fraction(1,1000), Fraction(1,2), Fraction(999,1000)]:
                pad_bounds(n,c,lam)
                cases += 1
print(f'Exact padding inequalities: {cases} checks at and around powers of 2^33')


# Directly serialize the nested table, using the shared unary ZMod 2 coding.
def number(i):
    return "10"*i+"0"


def table(items):
    return "".join("11"+number(i)+item for i,item in enumerate(items))+"0"


def output(M,n):
    return "1"+number(n)+table(table(number((M >> (i*n+j)) & 1) for j in range(n))
                               for i in range(n))


for n in range(4):
    for M in range(1 << (n*n)):
        length = (n+1)**3 + 2*n+2 + n*n + 2*M.bit_count()
        assert len(output(M,n)) == length
print("Encoded output lengths: all 531 binary matrices of orders 0 through 3")


# With L in (sigma, nu], the rank loss is worst at the lower end,
# and (L/2+kappa+1-sigma)/sqrt(L) is worst at the upper end.
for nu in range(10_000, 110_000):
    kappa = min(4*(isqrt(nu)+1), (nu+2)//3)
    sigma = (nu-kappa)//2
    assert 3*sigma >= nu+1 and sigma >= kappa+1
    assert (kappa+1)**2 <= 36*sigma
    assert 25*(nu+2*kappa+2-2*sigma)**2 <= 61**2*nu
print("Almost-linear rank and edits: 100000 exact endpoint checks, nu=10000..109999")
