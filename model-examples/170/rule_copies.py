"""Check note 170's two proof constants and repeat its arithmetic comparison.

Usage: python3 rule_copies.py /path/to/crypto-notes
This checks a particular witness, not the best possible lower bound.
"""
from itertools import count
from math import comb, isqrt
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Enable Python assertions.")

note = Path(sys.argv[1]) / "notes/000170-frege-mod-p-pigeonhole"
lean = note / "lean/FregeModP"


def require(path, *fragments):
    text = path.read_text()
    for fragment in fragments:
        assert fragment in text, (path.name, fragment)


require(lean / "Definitions/ProofSystem.lean",
        "abbrev System (p : ℕ) := List (Rule p)",
        "r ∈ F → Infers F Hypothesis", "| var _ | const _ => 1")
require(lean / "SmallRank/Lines.lean",
        "r.conclusion.size + (r.premises.map Formula.size).sum",
        "(F.map Rule.size).sum + 23")
require(lean / "SmallRank.lean", "refine ⟨6 * F.ruleSize + 6,")
require(lean / "LowerBounds.lean", "few_survive⟩ := small_rank p prime F", "locallyTrue_FPHP")
require(lean / "LowerBounds/Locality.lean", "Interprets (2 * r) Φ")
require(lean / "LowerBounds/Pigeons.lean", "LocallyTrue 1 (fun (μ")
require(lean / "Statements.lean", "C * c * ((p - 1) * t) ^ (d + 1) < 2 ^ s")
require(note / "tex/rank.tex", "an upper bound on the total size of each rule", "Let $C=R+8$")
require(note / "code/check_examples.py",
        "(n + 1) * (2 * n - 1) + 5 * n * comb(n + 1, 2) + functional * 5 * (n + 1) * comb(n, 2)",
        "isqrt(isqrt((2 ** s - 1) // C))")


def first(C, c):
    # The upstream comparison uses the paper's FPHP symbol count for n+1 pigeons.
    # For p=2, d=3, a=1, compare at the least n and largest t for each s.
    for s in count(1):
        n = (7 * 4 ** s) ** 6
        t = isqrt(isqrt((2 ** s - 1) // (C * c)))
        assert C * c * t**4 < 2**s <= C * c * (t + 1)**4
        symbols = (n + 1) * (2*n - 1) + 5*n*comb(n+1, 2) + 5*(n+1)*comb(n, 2)
        if t >= 1 and 2**t > 4 * n * symbols**2:
            return s, t, n


# A rule taking x to x costs 2 symbols. It is the only ordinary rule in this
# arithmetic example. No ordinary-rule completeness assumption is used.
results = []
for k in (1, 1024):
    C_paper = max(23, 2) + 8
    C_lean = 6 * (23 + 2 * k) + 6
    for label, C, c in (("paper", C_paper, 1), ("Lean", C_lean, 2)):
        s, t, n = first(C, c)
        print(f"{label}, {k} copies, C={C}, c={c}, first s={s}, t={t}, n=7^6 * 2^{12*s}")
        results.append((s, t, n))

paper_1, lean_1, paper_1024, lean_1024 = results
assert paper_1 == paper_1024 and paper_1[:2] == (54, 4909)
assert lean_1[:2] == (58, 5513) and lean_1024[:2] == (65, 6206)
assert lean_1024[2] == 2**84 * lean_1[2]
print("The least n in this comparison changes by a factor of 2^84.")
