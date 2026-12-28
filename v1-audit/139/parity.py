"""All binary gates on truth tables. No use of the support bound in the search."""
from fractions import Fraction
from itertools import combinations, product


def extrema(n, z, budget):
    # Assignment rows have n data bits low, z summation bits high.
    rows = 1 << (n + z)
    full = (1 << rows) - 1
    inputs = frozenset([0, full] + [sum(((x >> i) & 1) << x for x in range(rows))
                                     for i in range(n + z)])
    target = 0
    for i in range(n):
        target ^= sum(((x >> i) & 1) << x for x in range(rows))
    seen = set()
    outputs = set()

    def visit(wires):
        if wires in seen:
            return
        seen.add(wires)
        outputs.update(product(wires, repeat=2))
        if len(wires) == len(inputs) + budget:
            return
        candidates = set()
        # Distinct arguments suffice because unary gates and constants
        # are included among the sixteen truth tables.
        for a, b in combinations(wires, 2):
            vals = [0]
            for cell in (a & b, a & ~b, b & ~a, full ^ (a | b)):
                vals += [v | cell for v in vals]
            candidates.update(vals)
        for v in candidates - wires:
            visit(wires | {v})

    visit(inputs)
    low = high = 0
    for enable, sign in outputs:
        # The correlation numerator before normalization is over all rows.
        score = enable.bit_count() - 2 * (enable & (sign ^ target)).bit_count()
        if score == 0:
            continue
        # Choose the smallest allowed exponent that bounds every value.
        peak = 0
        mask = (1 << (1 << n)) - 1
        plus, minus = enable & ~sign, enable & sign
        values = [0]*(1 << n)
        for _ in range(1 << z):
            p, m = plus & mask, minus & mask
            for i in range(len(values)):
                values[i] += ((p >> i) & 1) - ((m >> i) & 1)
            plus >>= 1 << n
            minus >>= 1 << n
        peak = max(map(abs, values))
        exponent = (peak-1).bit_length()
        assert exponent <= z
        value = Fraction(score, 1 << (exponent + n))
        low, high = min(low, value), max(high, value)
    return len(seen), len(outputs), low, high


for n in (2, 3, 4):
    for z in range(n-1):
        states, cnt, low, high = extrema(n, z, n-2)
        assert low == -Fraction(1, 2)
        assert high == (Fraction(1, 2) if n > 2 else 0)
        print('data', n, 'aux', z, 'gates', n-2, 'states', states,
              'output pairs', cnt, 'correlation', low, high)
