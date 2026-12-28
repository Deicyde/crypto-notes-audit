"""Integer checks of the bisection variance argument."""
from itertools import product


def centered_sum_squares(values):
    return len(values) * sum(x*x for x in values) - sum(values)**2


def check_tables():
    # Every vertex reads its own bit and its successor's bit in K4.
    bits = list(product((0, 1), repeat=4))
    tables = list(product((0, 1), repeat=4))
    vectors = [[tuple(f[2*x[i]+x[(i+1) % 4]] for x in bits) for f in tables] for i in range(4)]
    variances = [centered_sum_squares(v) for v in vectors[0]]
    active = [[any(f[k] != f[k ^ j] for k in range(4)) for j in (2, 1)] for f in tables]
    tested = equal = 0
    for t in product(range(16), repeat=4):
        # Derive the actual maximum number of outputs affected by one bit.
        k = max(active[t[i]][0] + active[t[i-1]][1] for i in range(4))
        counts = [sum(row) for row in zip(*(vectors[i][t[i]] for i in range(4)))]
        lhs = centered_sum_squares(counts)
        rhs = k * sum(variances[j] for j in t)
        assert lhs <= rhs
        tested += 1
        equal += (k == 2 and lhs == rhs > 0)
    print('two-input families', tested, 'positive equalities at read count two', equal)

    # Now let all four vertices read all four bits and agree on the output.
    # Repeating a nonconstant function realizes equality for its exact read count.
    nonconstant = 0
    for truth in range(1 << 16):
        values = [(truth >> x) & 1 for x in range(16)]
        var = centered_sum_squares(values)
        assert centered_sum_squares([4*v for v in values]) == 4 * (4*var)
        nonconstant += (var > 0)
    print('identical nonconstant four-input functions at equality', nonconstant)


def budget():
    r = 2**18 + 241
    assert 120200 - (3*80120//2 + 10) == 10  # millionths
    assert 3 * 10**10 > 4 * 2**32
    assert 3 * (2_000_000**2) < 4 * 19**2 * 2**33
    assert 2 * 2_000_000 <= 2**33

    def fits(variance_per_vertex, n):
        # sqrt(variance_per_vertex * n) + 2 <= n / 100000
        return n >= 200000 and 10**10 * variance_per_vertex * n <= (n - 200000)**2

    for name, v, e in [('published estimate', 4**r, 2*r+34),
                       ('read estimate', 3 * 2**(r-2), r+33)]:
        assert fits(v, 2**e) and not fits(v, 2**(e-1))
        print(name, 'least power-of-two exponent for the stated error budget', e)
    assert fits(4**r, 2**525000)


if __name__ == '__main__':
    check_tables()
    budget()
