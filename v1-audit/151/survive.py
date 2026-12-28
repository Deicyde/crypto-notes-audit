"""Exact restriction probabilities for Note 151. No external packages."""
from fractions import Fraction as Q
from itertools import product


def fixed_count_law(n, p):
    """Weights of the binomial law for A or B, sharing a denominator."""
    q = (1 - p) / 2
    a, d = q.numerator, q.denominator
    b = d - a
    weights = [b**n]
    for t in range(n):
        w, rem = divmod(weights[-1] * (n - t) * a, (t + 1) * b)
        assert not rem
        weights.append(w)
    assert sum(weights) == d**n
    return weights, d**n


def survives(w, denominator, n, k):
    # Maximum attainable weight is n-B. B>=n-k forces A<=k.
    return Q(sum(w[:k+1])-sum(w[n-k:]), denominator)


def check_small():
    cells_checked = trials = 0
    for n in range(2, 9):
        for p in (Q(0), Q(1, 4), Q(1, 3), Q(1, 2), Q(1)):
            w, d = fixed_count_law(n, p)
            q = (1 - p) / 2
            a, b = q.numerator, q.denominator
            counts = [0]*n
            for rho in product((0, 1, None), repeat=n):
                ones, zeros = rho.count(1), rho.count(0)
                free = n - ones - zeros
                weight = a**(ones + zeros) * (b - 2*a)**free
                for k in range(1, n):
                    if ones <= k < ones + free:
                        counts[k] += weight
                    radius = max(0, min(k - ones, n - k - zeros))
                    assert 2*radius <= free
                    # Enumerate additional fixed ones and an even number of
                    # live variables. Check the two extreme layers by counts.
                    rmax = 0
                    for ones_added in range(free+1):
                        r = k - ones - ones_added
                        if r >= 1 and ones_added + 2*r <= free:
                            assert ones + ones_added + r - 1 == k - 1
                            assert ones + ones_added + r + 1 == k + 1
                            rmax = max(rmax, r)
                    assert rmax == radius
                    cells_checked += 1
            for k in range(1, n):
                assert Q(counts[k], d) == survives(w, d, n, k)
                trials += 1
    print("small exact threshold laws", trials, "restriction and layer checks", cells_checked)


def log_bracket(x):
    """Find e with 2^(-e-1) < x < 2^(-e), for the non-dyadic cases used here."""
    assert 0 < x < 1
    a, b = x.numerator, x.denominator
    e = b.bit_length() - a.bit_length()
    if a << e >= b:
        e -= 1
    assert a << e < b < a << (e+1)
    return e


check_small()
j, p = 13, Q(1, 4)
n, k = 2**j, 2**(j-2)
assert n == 4*k
assert Q(2)*(Q(13, 16)**4) == Q(28561, 32768) < Q(7, 8)
assert Q(7, 8)**6 < Q(1, 2)
degree = j*(j+3)//2
assert 10*degree <= k and (j+1)*(j+4) <= 2*j*(j+3)
assert 10*(12*15//2) <= 2**10
assert Q(1, 6) - Q(1, 10) == Q(1, 15)
assert p*p*k >= 16
assert Q(3, 16) - Q(1, 10*k) >= Q(1, 10)
w, d = fixed_count_law(4*k, p)
biased = survives(w, d, 4*k, k)
assert biased <= Q(sum(w[:k+1]), d) <= Q(28561, 32768)**k
assert 2*10**44 * 2**degree * biased + 8*k < (p*k)**2
w, d = fixed_count_law(2*k, p)
centered = survives(w, d, 2*k, k)
t = p*k/2
assert t.denominator == 1
union = Q(2*sum(w[k-int(t)+1:]), d)
assert 1 - centered <= union < Q(4, p*p*k)
assert 2**degree * biased < Q(1, 2**319)
assert 1 - centered < Q(1, 2**195) and union < Q(1, 2**51)
print("n k p leaf exponent", n, k, p, degree)
for label, x in (("untrimmed nonconstant", biased),
                 ("untrimmed expected parity leaves, upper bound", 2**degree * biased),
                 ("trimmed constant", 1 - centered),
                 ("trimmed radius below 256, union bound", union)):
    e = log_bracket(x)
    print(label, "strictly between 2^(-%s) and 2^(-%s)" % (e + 1, e))
