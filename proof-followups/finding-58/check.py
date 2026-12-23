"""Finite checks for Note 216. Standard library only. Run without -O."""
from decimal import Decimal
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise SystemExit("Run without -O to enable checks.")

# Rule/Messages.lean and tex/rule.tex. Work in the chosen color's coordinates.
labels = (-2, -1, 1, 2)
messages = range(-5, 6)


def psi(label, a, b):
    if abs(label) == 2:
        return 5 if label > 0 else -5
    pos = min(5, (label == 1) + max(a, 0) + max(b, 0))
    neg = min(5, (label == -1) + max(-a, 0) + max(-b, 0))
    return pos - neg


def takes(label, a, b, c, eta):
    if abs(label) == 2:
        return label == 2
    scores = (a + psi(label, b, c), b + psi(label, a, c), c + psi(label, a, b))
    return sum(2 * s > eta for s in scores) >= 2


for l, a, b in product(labels, messages, messages):
    v = psi(l, a, b)
    assert v in messages and v == -psi(-l, -a, -b)
    assert v <= psi(l, min(a+1, 5), b) and v <= psi(l, a, min(b+1, 5))
    if abs(l) == 2:
        assert v == psi(l, -5, -5)
print("PASS 484 sends: range, sign reversal, monotonicity, pinned constancy")
for eta, l, a, b, c in product((-1, 1), labels, messages, messages, messages):
    v = takes(l, a, b, c, eta)
    assert v != takes(-l, -a, -b, -c, -eta)
    for i in range(3):
        args = [a, b, c]
        args[i] = min(5, args[i]+1)
        assert v <= takes(l, *args, eta)
    if abs(l) == 2:
        assert v == takes(l, -5, -5, -5, eta)
print("PASS 10648 color decisions: sign reversal including ties, monotonicity, pinned constancy")

# Run/Segments.lean lines 15-24 and Certificate/Program.lean lines 92-95.
segments = [
    (166000, 619000, 1086000, 9), (181000, 638000, 1104000, 7),
    (244000, 713000, 1162000, 5), (169000, 624000, 1101000, 8),
    (138000, 590000, 1074000, 10), (147000, 605000, 1081000, 9),
    (94000, 549000, 1030000, 19), (79000, 540000, 1012600, 29),
    (68000, 533000, 1000150, 90),
]
M = 10**6
k = 52
ends = []
for a, b, c, n in segments:
    assert 0 <= min(a, b, c) <= max(a, b, c) <= 2*M
    t = 0
    for _ in range(n):
        num = (M-t)**2*a + 2*t*(M-t)*b + t*t*c
        t = min(M, num // M**2)
        assert 0 <= F(t, M) <= F(num, M**3) and t <= M
    assert t == M
    k += n
    ends.append(k)
assert k <= 240
print("PASS segment end rounds:", *ends, " | unused rounds:", 240-k)

# Run/Numbers.lean, Run.lean, Rule/Truncation.lean and Transfer.lean.
def decimal(x):
    return Decimal(x.numerator) / Decimal(x.denominator)


kappa = 1 - F(2, 10**9)
assert 0 < kappa**2 < kappa < 1
lower = [F(s) for s in ("0.5000007", "0.4999976", "0.4599418", "0.4599386")]
for raw, bound in zip((5000008, 4999977, 4599419, 4599387), lower):
    assert kappa**2 * F(raw, 10**7) >= bound
print("PASS four probability lower bounds after kappa^2")
loss = F(1, 10**12)
cut = 1 - sum(lower[2:]) + 2*loss
bias = F(1, 2) - min(lower[:2]) + loss
assert cut <= F("0.08012") and bias <= F("0.00001")
print("PASS cut <=", decimal(cut), " | bias <=", decimal(bias))
budget = F(3, 2)*F("0.08012") + F("0.00001") + F(1, 2**17)
slack = F("0.1202") - budget
exp = 2*(2**18 + 241 + 17 + 2)
assert slack > 0 and exp <= 525000
print("PASS transfer <=", decimal(budget), " | slack =", decimal(slack))
print("PASS required exponent", exp, "<= 525000")


# Optional source cross-check for the numbers replayed above.
if __name__ == "__main__":
    from pathlib import Path
    import re
    import sys

    if len(sys.argv) == 2:
        root = Path(sys.argv[1]) / "lean/Bisection"
        text = (root / "Run/Segments.lean").read_text()
        parsed = re.findall(r"^  \| (\d+|_) => ⟨(\d+), (\d+), (\d+), (\d+)⟩$", text, re.M)
        assert [i for i, *_ in parsed] == [str(i) for i in range(8)] + ["_"]
        assert [tuple(map(int, row[1:])) for row in parsed] == segments
        text = (root / "Run/Numbers.lean").read_text()
        seen = dict(re.findall(r"^theorem (\w+) : (\d+) ≤ lastBound ", text, re.M))
        assert seen == {"one_red": "5000008", "one_blue": "4999977",
                        "both_red": "4599419", "both_blue": "4599387"}
        assert "10 ^ 7 * lastStepFrom" in text
        print("PASS segment parameters and final integer bounds match the Lean source.")
