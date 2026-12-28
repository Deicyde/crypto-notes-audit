"""Exact Boolean-cube calculation. No third-party libraries or floating point."""
from fractions import Fraction as Fr


def subs(mask):
    while True:
        yield mask
        if mask == 0:
            break
        mask = (mask-1) & mask


def cube(k, blocks, lives, horizon):
    n = len(lives)
    count = 1 << n
    all_points = (1 << count) - 1
    low = [all_points // ((1 << (1 << i)) + 1) for i in range(n)]
    base = [sum((x & block) == 0 for block in blocks) for x in range(count)]
    table = {}
    for value in set(base):
        bits = bytearray((count+7)//8)
        for x, v in enumerate(base):
            if v == value:
                bits[x >> 3] |= 1 << (x & 7)
        table[value] = int.from_bytes(bits, 'little')

    # Multilinear coefficients, independently of any block formula.
    coeff = base.copy()
    for i in range(n):
        step = 1 << i
        for x in range(count):
            if x & step:
                coeff[x] -= coeff[x ^ step]
    mon = [s for s, c in enumerate(coeff) if c]
    assert 0 in mon

    def derivatives(rows, start, w):
        # Mixed differences of actual values, packed by their values.
        support = all_points ^ rows.get(0, 0)
        if not support:
            return
        degree = max((s ^ w).bit_count() for s in mon if s & w == w)
        yield w, (support, degree)
        for i in range(start, n):
            if not lives[i]:
                continue
            step = 1 << i
            next_row = {}
            for high, high_points in rows.items():
                for lo, lo_points in rows.items():
                    zeroes = lo_points & (high_points >> step) & low[i]
                    if zeroes:
                        next_row[high-lo] = next_row.get(high-lo, 0) | zeroes | (zeroes << step)
            yield from derivatives(next_row, i+1, w | (1 << i))

    deriv = dict(derivatives(table, 0, 0))
    alive = sum(1 << i for i, life in enumerate(lives) if life)
    assert set(deriv) == {w for s in mon for w in subs(s & alive)}

    def expand(row, freed):
        for i in range(n):
            if freed >> i & 1:
                step = 1 << i
                filled = (row | (row >> step)) & low[i]
                row = filled | (filled << step)
        return row

    def experiment(life):
        last = max(life)
        def u(c):
            return sum(1 << i for i, ell in enumerate(life) if ell >= c)
        sets = [u(c) for c in range(last+2)]
        def threshold(w, b):
            # Costs increase past c=last+1, after all variables are gone.
            return min((w & sets[c+1]).bit_count()+k*c for c in range(b, last+1))
        scores = {s: s.bit_count()+threshold(s, 0) for s in mon}
        win = [s for s in mon if scores[s] == max(scores.values())]
        assert len(win) == 1
        winning = win[0]
        d = threshold(winning, 0)
        assert winning.bit_count() < d+k
        def measure(d):
            product = Fr(1)
            records = []
            prev = None
            for b in range(last+1):
                qual = {w: threshold(w, b) for w in deriv if w & ~sets[b+1] == 0}
                highest = max(qual.values())
                row = 0
                degree = -1
                for w, cutoff in qual.items():
                    if cutoff >= d:
                        supp, deg = deriv[w]
                        row |= supp
                        degree = max(degree, deg)
                assert row and degree < 2*k*b+k
                if b:
                    assert highest-2*k*b < d <= highest
                    freed = sets[b] ^ sets[b+1]
                    larger = expand(row, freed)
                    assert not (prev & ~larger)
                    product *= Fr(larger.bit_count(), row.bit_count())
                    records.append((highest, degree, row.bit_count(), larger.bit_count()))
                else:
                    assert row.bit_count() * 2**(k-1) >= count
                prev = row
            assert prev == deriv[0][0]
            return product, records
        # Both admission predicates agree here, since every nonzero
        # derivative is already of degree <= 3*k for b >= 1.
        assert max(deg for _, deg in deriv.values()) <= 3*k
        maxima = Fr(1)
        for b in range(1, last+1):
            limits = {w: threshold(w, b) for w in deriv if w & ~sets[b+1] == 0}
            largest = max(limits.values())
            peak = Fr(1)
            for d0 in range(largest-2*k*b+1, largest+1):
                row = 0
                for w, bound in limits.items():
                    if bound >= d0:
                        row |= deriv[w][0]
                inc = expand(row, sets[b] ^ sets[b+1])
                peak = max(peak, Fr(inc.bit_count(), row.bit_count()))
            maxima *= peak
        return winning, d, measure, maxima

    raw, cap = experiment(lives), experiment([min(t, horizon) for t in lives])
    print(f"n={n}, kappa={k}, h={horizon}, support={deriv[0][0].bit_count()}/{count}, "
          f"monomials={len(mon)}, nonzero eligible-at-some-threshold derivatives={len(deriv)}")
    for title, exp, d in (("capped winner", cap, cap[1]),
                          ("raw with capped guess", raw, cap[1]),
                          ("raw winner", raw, raw[1])):
        product, records = exp[2](d)
        print(f"  {title}: D={d}, product={product}, (max D, degree, before, after)={records}")
    print(f"  products of maxima: original={raw[3]}, capped={cap[3]}")
    return raw, cap


if __name__ == '__main__':
    assert __debug__
    a, b = (1 << 9)-1, ((1 << 8)-1) << 9
    orig, clipped = cube(5, [a,b], [1]*9+[2]*7+[0], 1)
    assert orig[:2] == (b,7) and clipped[:2] == (a,5)
    assert clipped[2](5)[0] == orig[2](5)[0] == Fr(131072,767)
    assert orig[3] == clipped[3] == Fr(131072,767)
    assert orig[2](7)[0] == Fr(65664,767)
    assert orig[2](5)[0] / orig[2](7)[0] == Fr(1024,513)
    orig, clipped = cube(2, [1], [1], 0)
    assert orig[2](0)[0] == orig[2](1)[0] == 2 and clipped[2](0)[0] == 1
