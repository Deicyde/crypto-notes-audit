"""Independent finite checks for Note 171. Standard library only, Python 3.9+."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb

# Integers +/-i encode positive/negative literals on variable i-1.
def canonical(row):
    return tuple(sorted(row, key=abs))


def sat(rows):
    variables = sorted({abs(lit) for row in rows for lit in row})
    for bits in product((False, True), repeat=len(variables)):
        value = dict(zip(variables, bits))
        if all(any(value[abs(lit)] == (lit > 0) for lit in row) for row in rows):
            return True
    return False


def onto(m, r):
    # Length-m words using each of r symbols at least once.
    return sum((-1)**i * comb(r, i) * (r-i)**m for i in range(r+1))


def small_law():
    n, k, m = 4, 2, 16
    pairs = list(combinations(range(1, n+1), k))
    options = [[()] + [(a*i, b*j) for a, b in product((1, -1), repeat=2)]
               for i, j in pairs]
    # Overlap <= 1 allows absence or one distinct sign choice per support.
    # All these profiles have degree <= 3, below the bound 8.
    counts, unsat = Counter(), Counter()
    for profile in product(*options):
        rows = [row for row in profile if row]
        counts[len(rows)] += 1
        if not sat(rows):
            unsat[len(rows)] += 1
    assert sum(counts.values()) == 5**6
    assert unsat == Counter({6: 48})
    # For each profile, count every draw sequence using all of its rows.
    # In the ordered event each used row has two possible fixed orders.
    canonical_p = sum(Fraction(count * onto(m, r), 24**m)
                      for r, count in unsat.items())
    ordered_p = sum(Fraction(count * 2**r * onto(m, r), 48**m)
                    for r, count in unsat.items())
    assert canonical_p == 1024 * ordered_p
    print("n=4 k=2 m=16 q=c=1. Profiles checked:", sum(counts.values()))
    print("Unsatisfiable profiles by distinct support count:", dict(unsat))
    print("P(unsatisfiable and sparse), canonical:", canonical_p)
    print("P(unsatisfiable and sparse), ordered:  ", ordered_p)
    print("Ratio:", canonical_p / ordered_p)


def sparse_stats(rows):
    # Width two on distinct variables. Two distinct rows overlap in both
    # variables exactly when they have the same unsigned support.
    assert all(len(row) == 2 and abs(row[0]) != abs(row[1]) for row in rows)
    raw = Counter(abs(lit) for row in rows for lit in row)
    distinct = set(rows)
    degree = Counter(abs(lit) for row in distinct for lit in row)
    supports = {tuple(sorted(map(abs, row))) for row in distinct}
    overlap = 2 if len(supports) < len(distinct) else int(max(degree.values()) > 1)
    return len(raw), max(raw.values()), len(distinct), max(degree.values()), overlap


def cost_and_subformulas(row):
    # Literal, binary disjunction, unit, or the constant false.
    subs = {("var", abs(lit)-1) for lit in row}
    subs.update(("not", abs(lit)-1) for lit in row if lit < 0)
    if len(row) == 2:
        subs.add(("or", *row))
    if not row:
        subs.add(("const", False))
    return sum(1 + (lit < 0) for lit in row) + (len(row) != 1), subs


def large_witness():
    # Two implication chains from x to not x and from not x to x.
    chains = [(1, 33, 2, 34, -1), (-1, 35, 3, 36, 1)]
    hypotheses = [(-a, b) for chain in chains for a, b in zip(chain, chain[1:])]
    assert not sat(hypotheses)
    signs = {tuple(map(abs, canonical(row))): canonical(row) for row in hypotheses}
    assert len(signs) == 8
    base = [signs.get((i, j), (i, j))
            for offset in range(0, 256, 64)
            for i in range(offset+1, offset+33)
            for j in range(offset+33, offset+65)]
    before, after = base + [base[0]], base + [base[0][::-1]]
    assert 4*256 <= len(before) == len(after) == 4097 <= 4*256*8
    assert list(map(canonical, before)) == list(map(canonical, after))
    assert sparse_stats(before) == (256, 33, 4096, 32, 1)
    assert sparse_stats(after) == (256, 33, 4097, 33, 2)
    print("n=256 k=2 m=4097 q=c=1. (variables, raw maximum, distinct rows, degree, overlap)")
    print("Before:", sparse_stats(before))
    print("After: ", sparse_stats(after))
    print("Core clauses:", hypotheses)
    # Sound schematic rules on arbitrary Boolean values.
    for p, q, r in product((False, True), repeat=3):
        assert not ((p or q) and ((not q) or r)) or (p or r)
        assert not (p or p) or p
        assert not (p and (not p))
    # Every line is a literal, false or an OR of two literals, so depth <= 1.
    lines = hypotheses.copy()
    for offset in (0, 4):
        left, pivot = hypotheses[offset]
        for neg, right in hypotheses[offset+1:offset+4]:
            assert pivot > 0 and neg == -pivot
            assert (left, pivot) in lines and (neg, right) in lines
            lines.append((left, right))
            pivot = right
        assert pivot == left and (left, left) in lines
        lines.append((left,))
    assert (1,) in lines and (-1,) in lines
    lines.append(())
    for rows in (before, after):
        assert set(map(canonical, hypotheses)) <= set(map(canonical, rows))
    costs, subs = zip(*(cost_and_subformulas(row) for row in lines))
    distinct = len(set().union(*subs))
    assert len(lines) == 17 and distinct <= sum(costs) < 256
    print("Shared depth-one refutation. Lines, symbols, distinct subformulas:",
          len(lines), sum(costs), distinct)


def design_sizes():
    for k in (32, 64, 128, 256, 512):
        n, m = 2**k, 2**(2*k)
        N = n // k
        assert k*N == n and N & (N-1) == 0 and N >= k**2
        assert k**2 * N**2 == m and k**2 * N == n*k
        for c in (1, 3, 4):
            delta = n*k**c
            extra = delta - n*k
            assert extra <= N**2 - n*k
            assert extra == 0 or n*k + N <= delta
            for t in (1, m//4):
                assert extra + t <= m - N**2 - n*k
                assert m - (extra+t) + extra == m-t >= 3*m//4
    print("Quadratic design counts checked for k=32,64,128,256,512 and c=1,3,4.")


if __name__ == "__main__":
    small_law()
    large_witness()
    design_sizes()
