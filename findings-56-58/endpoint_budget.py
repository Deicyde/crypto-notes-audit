"""Note 216, exact propagation of the four published numerical premises.

No upstream checkout required. With one optional argument, point to the
000216-cubic-bisection-tree-bound directory to compare source constants.
"""
if not __debug__:
    raise RuntimeError("This check requires assertions.")

from fractions import Fraction as Q
from decimal import Decimal, localcontext
from pathlib import Path
import re
import sys

# Order throughout is red, blue, red-red, blue-blue.
paper = (5000012, 4999982, 4599423, 4599393)
kernel = (5000008, 4999977, 4599419, 4599387)
rounded = (5000007, 4999976, 4599418, 4599386)


def check_sources(note):
    root = note / 'lean' / 'Bisection'
    nums = (root / 'Run' / 'Numbers.lean').read_text()
    bounds = dict(re.findall(r'theorem (one_red|one_blue|both_red|both_blue) : (\d+) ≤ lastBound', nums))
    assert tuple(int(bounds[k]) for k in ('one_red', 'one_blue', 'both_red', 'both_blue')) == kernel
    book = (note / 'tex' / 'rule.tex').read_text()
    assert all(f'0.{x:07d}' in book for x in paper)
    run = (root / 'Run.lean').read_text()
    assert all(f'0.{x:07d}' in run for x in rounded)
    assert 'κ ^ 2 * (n / 10 ^ 7)' in run
    assert 'def κ : ℝ := 1 - 2 / 10 ^ 9' in (root / 'Rule' / 'Grid.lean').read_text()
    assert '1 / 10 ^ 12' in (root / 'Rule' / 'Truncation.lean').read_text()
    claim = (root / 'Statements.lean').read_text()
    assert 'IsLocalRule (2 ^ 18 + 241) col ∧ cutProbability col ≤ 0.08012 ∧ bias col ≤ 0.00001' in claim
    assert '2 ^ 525000 ≤ Fintype.card V' in claim and '0.1202 * Fintype.card V' in claim
    assert 'rule.hasBisection (k := 17)' in (root / 'Transfer.lean').read_text()


if len(sys.argv) > 1:
    check_sources(Path(sys.argv[1]))


def dec(x):
    with localcontext() as ctx:
        ctx.prec = 50
        return format(Decimal(x.numerator) / Decimal(x.denominator), 'f')


def stats(bounds, loss):
    red, blue, rr, bb = (v - loss for v in bounds)
    assert all(v >= 0 for v in (red, blue, rr, bb))
    cut = 1 - rr - bb
    bias = Q(1, 2) - min(red, blue)
    direct = Q(3, 2) * cut + bias
    pair = max(Q(3, 2) - 2*rr - bb, Q(3, 2) - rr - 2*bb)
    assert pair == Q(3, 2) * cut + abs(rr - bb) / 2
    return cut, bias, direct, pair


def probs(xs):
    return tuple(Q(x, 10**7) for x in xs)


cap_cut, cap_bias, claim = map(Q, ('0.08012', '0.00001', '0.1202'))
kappa = 1 - Q(2, 10**9)
loss = Q(1, 10**12)
raw = tuple(x * kappa**2 for x in probs(kernel))
assert all(x >= y for x, y in zip(raw, probs(rounded)))
paper_cut, paper_bias, _, _ = stats(probs(paper), 0)
assert (paper_cut, paper_bias) == (Q('0.0801184'), Q('0.0000018'))
print("Paper ideal cut and bias:", dec(paper_cut), dec(paper_bias))
print("Four lower bounds after kappa^2:", *(dec(x) for x in raw))
cut, bias, direct, pair_only = stats(probs(rounded), loss)
assert (cut, bias) == (Q('0.080119600002'), Q('0.000002400001'))
assert direct == Q('0.120181800004') and pair_only == Q('0.120181000003')
assert (cap_cut - cut, cap_bias - bias) == (Q('0.000000399998'), Q('0.000007599999'))
print("Lean cut and bias after truncation:", dec(cut), dec(bias))
print("Proposition 7.1 margins:", dec(cap_cut - cut), dec(cap_bias - bias))

R = 2**18 + 241
n = 525000
assert 2 * (R + 17 + 2) == 524808 <= n
assert 2 * R + 34 == 524804 < n
via_prop = Q(3, 2) * cap_cut + cap_bias + Q(1, 2**17)
assert via_prop == Q('0.12019762939453125') < claim
print("Lean route using Proposition 7.1:", dec(via_prop))
print("Final margin on that route:", dec(claim - via_prop))
print("Direct pre-transfer coefficient:", dec(direct))
print("Pair-only pre-transfer coefficient:", dec(pair_only))


def transfer_error(exponent):
    # Both normalized error terms decrease with N. Evaluate at N=2^exponent.
    assert exponent % 2 == 0 and exponent >= 2*R
    return Q(1, 2**(exponent//2 - R)) + Q(2, 2**exponent)


error = transfer_error(n)
assert n//2 - R == 115 and error < Q(1, 10**34)
assert pair_only + error < Q('0.120182')
assert pair_only + transfer_error(524802) < claim
print("Theorem 6.4 finite-size term per vertex at 2^525000: < 10^-34")
print("Pair-only route succeeds at 0.120182 for N >= 2^525000.")
print("Pair-only route succeeds at 0.1202 for N >= 2^524802.")

# Sensitivity to reducing each of the two same-color lower bounds by d.
# This tests numerical sufficiency, not probability estimates for a new rule.
d = Q('0.000006')
assert cut + 2*d > cap_cut
assert pair_only + 3*d + error < claim
assert pair_only + 3*Q('0.0000064') > claim
print("Decrease each pair bound by 0.000006: cut bound", dec(cut + 2*d),
      "and pair-only coefficient", dec(pair_only + 3*d))
print("Decrease each by 0.0000064: pair-only numerical test no longer suffices.")
