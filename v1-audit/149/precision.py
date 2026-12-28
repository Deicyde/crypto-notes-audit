"""Independent integer checks for the two-part coefficient in Precision.md."""
from itertools import product
from math import prod

# Input digit x + 2*y. Rows are adapted basis functions +, -, A, B.
basis = ((1, 1, 1, 1), (2, 2, 2, -2), (2, 0, 2, 0), (2, 2, 0, 0))
bar = (1, 0, 2, 3)


def expand(vec, length):
    """Convert truth table to adapted coefficients with common factor 4**length."""
    step = 1
    for _ in range(length):
        for base in range(0, len(vec), 4 * step):
            for j in range(base, base + step):
                v0, v1, v2, v3 = vec[j:j + 4 * step:step]
                minus = v1 + v2 - v3 - v0
                a, b = 2 * (v0 - v1), 2 * (v0 - v2)
                plus = 4 * v0 - 2 * (minus + a + b)
                vec[j:j + 4 * step:step] = plus, minus, a, b
        step *= 4
    return vec


def index(label):
    return sum(x * 4**i for i, x in enumerate(reversed(label)))


def test(w):
    s, c = 2 * w, 2 ** (w + 1)
    length = s + 2
    factor = 4**length
    # One zero-delta label per mirror orbit on two inactive blocks.
    tails = [(0, 1)] + list(product((2, 3), repeat=2))
    words = list(product(range(4), repeat=length))
    second = sum(t.count(0) - t.count(1) > s for t in words)
    def gate(z):
        return all((z[i] ^ z[i+1]) & 2 for i in range(0, s, 2))

    agreements = sum(gate(z) == z.count(3) % 2 for z in words)
    assert 2 * agreements - len(words) == 2**length
    for gamma in tails:
        eta = (2,) * s + gamma
        tables = [[0] * factor for _ in range(2)]
        for j, z in enumerate(words):
            value = (2**w * gate(z)) * prod(basis[t][x] for t, x in zip(eta, z))
            tables[z.count(3) % 2][j] = value
        u, v = (expand(t, length) for t in tables)
        for target in tails:
            tau = (0,) * s + tuple(bar[x] for x in target)
            i, j = index(tau), index(tuple(bar[x] for x in tau))
            beta = (-1)**(s + w) * (target == gamma)
            assert u[j] + v[j] == factor * beta
            # d1(p e_eta) - p e'_eta in the e'_tau coordinate.
            raw = (u[i] + 2**s * u[j]) - (v[i] - 2**s * v[j])
            assert 2 * raw == factor * c**2 * beta
    print(f'w={w}, L={length}: {factor} inputs per first-part column, '
          f'{len(tails)**2} entries, {second} second-part arrows, '
          f'{len(tails)*second} diagonal units after scaling')


def full_coefficient(r, f):
    return sum((-1)**(r - sum(z)) * f(z[0], prod(z[1:]))
               for z in product((0, 1), repeat=r))


for w in (1, 2, 3):
    test(w)
for r in range(2, 10):
    # Common factor 2**(1/D) removed from both functions.
    assert full_coefficient(r, lambda x, y: (1-x)*(1-2*y)) == 2
    assert full_coefficient(r, lambda x, y: 1-2*x*y) == -2
print('Local coefficient -1 verified for block widths 2 through 9')
w = 10 * 3**2
L, s = 50 * w**2, 2 * w
assert (4 * L) // (100 * w**2) == 2
den = 8 * (2 * (L - s) + 1)
exponent = 2 * (2 * L - s) - den.bit_length()
assert den < (1 << den.bit_length())
print(f'IP: w={w}, L={L}, m={2*L}, denominator={den}, minor size > 2^{exponent}')
