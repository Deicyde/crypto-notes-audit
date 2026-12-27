"""Exact compressed check for Note 192. Python 3.10+, standard library.

Usage: python3 check.py /path/to/crypto-notes
Reads the pinned Git objects. No Lean build or modification of the checkout.
"""
from collections import Counter
from functools import cache
from itertools import chain
from pathlib import Path
from subprocess import check_output
import re
import sys

PIN = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
ROOT = "notes/000192-word-equations-length-undecidable/lean/WordEquations/"
SOURCE = Path(sys.argv[1]).resolve()


def read(module):
    return check_output(["git", "-C", str(SOURCE), "show",
                         f"{PIN}:{ROOT}{module}.lean"], text=True)


# Read the four actual sides, verifying their local names and order.
body = read("Translation").split("def divisibilitySystem ", 1)[1].split(
    "def borderEquations ", 1)[0]
assert re.findall(r"let (\w+) := var (\d+)", body) == [
    ("X", "0"), ("Z₁", "1"), ("Z₂", "2"), ("Y", "3")]
sides = [tuple(block.replace("letter ", "").split(", "))
         for block in re.findall(r"\[([^\[\]]+)\]", body)]
assert sides == [("a", "X", "Z₁"), ("Z₁", "a", "Y"),
                 ("Z₂", "b", "Y"), ("b", "X", "Z₂")]
squares = read("Squares")
base, exponent = map(int, re.search(
    r"def K : ℕ := (\d+) \* 10 \^ (\d+)", squares).groups())
K = base * 10**exponent
assert K == 20_000_000_000_000
assert "system.map fun E => (lengthForm E.left).sub (lengthForm E.right)" in read("Gadgets")
assert "![u ξ - 1, v ξ, v ξ]" in read("Translation")
assert "∀ j : ℕ, j < 4 → u + j ∣ v + j * u" in squares
print("Pinned source", PIN, "K", K)
print("Divisibility sides", sides)


def normalize(runs, U):
    """Sound run rewrites. Q abbreviates a^(U-1)b. Equality suffices."""
    result = []

    def push(c, n):
        if not n:
            return
        if result and result[-1][0] == c:
            n += result.pop()[1]
        result.append((c, n))

    for c, n in runs:
        assert n >= 0
        if c == "b" and n and result and result[-1] == ("a", U-1):
            result.pop()
            push("Q", 1)
            n -= 1
        push(c, n)
    return result


def slipped_pair(U, V):
    """Check equality of the joined words and the two failed length rows."""
    q, r = divmod(V, U)
    assert U >= 3 and r == U-2 and q >= 0
    values = {"a": [("a", 1)], "b": [("b", 1)],
              "X": [("a", U-2), ("b", 1)], "Y": [],
              "Z₁": [("Q", q), ("a", U-2)], "Z₂": [("b", V)]}

    def size(word):
        return sum(n*(U if c == "Q" else 1) for c, n in word)

    def substitute(side):
        return list(chain.from_iterable(values[v] for v in side))

    assert [size(values[v]) for v in ("X", "Z₁", "Z₂")] == [U-1, V, V]
    l1, r1, l2, r2 = map(substitute, sides)
    assert normalize(l1 + l2, U) == normalize(r1 + r2, U)
    delta = size(l1) - size(r1), size(l2) - size(r2)
    assert delta == (U-1, 1-U)
    return delta


# Check the abbreviation rules on small, expanded binary words too.
for U in range(3, 15):
    for q in range(8):
        V = q*U + U-2
        slipped_pair(U, V)
        X = "a"*(U-2) + "b"
        Z1, Z2 = ("a"+X)*q+"a"*(U-2), "b"*V
        assert "a"+X+Z1+Z2+"b" == Z1+"ab"+X+Z2
print("Expanded pair checks", 12*8)


@cache
def bound_certificate(u):
    """Find P with x >= u^2 and verify nested iterates for all nine triples.
    Uses the implication nested iterate => admissible in ThreeBorders.lean.
    """
    m = 300*u
    x, y, z = 1400*u, 800*u, 400*u
    k = 0
    while x < u*u:
        x, y, z = x+y+z, x, y
        k += 1
    for j in range(3):
        t = z+j
        triples = [(x, y, t), (x+t, x-t, 2*y+t-x), (y+t, x-y, y-t)]
        for i, b, c in triples:
            for _ in range(k):
                i, b, c = b, c, i-b-c
            assert m <= c and max(2*c-b, 2*b-i, i-b-c) < m
    print(f"Bound u={u} first={x} steps={k} nested=9/9")
    return x


def large_square(u, lower, counts, violations):
    v = u*u - 2*lower
    assert u >= K and 0 <= v <= bound_certificate(u)
    counts["large squares"] += 1
    counts["triples"] += 9
    for j in range(4):
        U, V = u+j, v+j*u
        counts["divisibility pairs"] += 1
        if lower:
            assert V % U != 0
            violations.append((U, V, *slipped_pair(U, V)))
        else:
            # X=Y=a^(U-1), Z1=(aX)^u and Z2=(bX)^u work exactly.
            assert V == u*U
    return v


def ordinary_square(t, corrupt_middle, counts, violations):
    a, b, c = [large_square(K+j*t, corrupt_middle and j == 1, counts, violations)
               for j in range(3)]
    v, r = divmod(c-2*b+a, 2)
    assert r == 0 and v == t*t + 2*corrupt_middle
    return v


def replay(target, change):
    # The suffixes of x^64. The constant monomial, when present, also uses eta[0].
    counts, violations = Counter(), []
    eta = [1]
    for k in range(1, 65):
        x, y = 1, eta[k-1]
        bad_index = (0 if target == 0 else 2) if change and k == 64 else None
        a, b, c = [ordinary_square(t, i == bad_index, counts, violations)
                   for i, t in enumerate([x, y, x+y])]
        w, remainder = divmod(c-a-b, 2)
        assert remainder == 0 and w >= 0
        eta.append(w)
    assert len(violations) == (4 if change else 0)
    assert eta[-1] == (target if change else 1)
    assert (eta[-1] - target*eta[0] == 0) == change
    assert all(l != 0 and r != 0 for _, _, l, r in violations)
    print(f"x^64-{target} change={change} eta64={eta[-1]} final row={eta[-1]-target}"
          f" failed alignment rows={2*len(violations)}")
    if change:
        for U, V, left, right in violations:
            print(f"  U={U} V={V} length differences {left:+} {right:+}")
    return counts


for target in (0, 2):
    for change in (False, True):
        counts = replay(target, change)
        assert counts == {"large squares": 576, "triples": 5184,
                          "divisibility pairs": 2304}
print("Per case", dict(counts))
