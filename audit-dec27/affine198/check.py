"""Exact integer checks at selected logarithmic lengths, no float roots."""
from pathlib import Path
import sys


def check_sources(root):
    base = root / "notes/000198-affine-extractors-negligible-error/lean/AffineExtractors"
    pieces = {
        "Statements.lean": ["def chi (n : ℕ) : ℕ := 6 * Nat.clog 2 n",
            "BitString (9 * k / 10), Explicit AExt"],
        "Parameters.lean": ["2 ^ (Nat.log 2 k / 28 - Nat.clog 2 (8 * chi n))",
            "2 ^ (Nat.log 2 k / r + 1)", "dimension : 10 * (8 * L * chi n) ^ 28 ≤ k",
            "entropy : 200 * ν ≤ k", "seed : 23000 * ν ^ 2 ≤ 8 * L * chi n",
            "total_error : (2 : ℝ) ^ (23000 * ν ^ 2) * 2 ^ (-(L / 2 : ℝ)) + 2⁻¹ ^ ν ≤ 2 ^ (-(k : ℝ) ^ (1 / 90 : ℝ))"],
        "Main.lean": ["electionExtractor n (binSize n k)"],
        "LongOutput.lean": ["let ν := roughRoot 90 k + 1",
            "resize (23000 * ν ^ 2) (AExt n (roughRoot 40 k) x)"],
        "Lengthening.lean": ["(h : IsAffineExtractor (k - m) ε AExt)"],
    }
    for filename, snippets in pieces.items():
        source = (base / filename).read_text(encoding="utf-8")
        for chunk in snippets:
            if chunk not in source:
                raise RuntimeError(f"source changed in {filename}: {chunk}")
    print("pinned formula fragments checked:", sum(map(len, pieces.values())))


def compare(c, k):
    # n = 2^c, so c^100 is exactly the minimum permitted k.
    a = k.bit_length() - 1
    assert c >= 1000 and c**100 <= k and a < c
    chi = 6*c
    L = 1 << (a//40 + 1)
    v = (1 << (a//90 + 1)) + 1
    m = 8*L*chi
    d = 23000*v**2
    assert 8*chi <= L and 0 < v and c <= v and 200*v <= k
    assert d <= m and 2*(d+v) <= L and k < (v-1)**90
    return 10*m**28 <= k


def main():
    if len(sys.argv) == 2:
        check_sources(Path(sys.argv[1]))
    # Every other condition also holds at this example, isolating dimension.
    assert not compare(3 << 92, 1 << 9360)
    print("counterexample at c = 3*2^92, k = 2^9360: only dimension fails")
    cases = 0
    for j in range(94, 109):
        for c in (1 << j, (1 << j) + 1, 3 << (j-1), (1 << (j+1))-1):
            minimum = c**100
            a = minimum.bit_length()
            for k in (minimum, minimum+1, (1 << a)-1, 1 << a, (1 << a)+1,
                      (1 << (40*(a//40+1)))-1, 1 << (40*(a//40+1))):
                assert compare(c, k)
                cases += 1
    print("admissible long-output parameter checks:", cases)
    for i in range(6, 18):
        a = 84 << i
        # n=k=2^a. Use scaled ratios to avoid constructing n.
        div = (48*a-1).bit_length()
        assert div == 12+i and a//28 >= div and a % 28 == 0
        assert 64*(48*a) == 63*(1 << div)
    print("short-output bin ratios: 12 cases, all exactly 63/64")
    print("coefficient rounding:", 10*(96*257)**28 < 256**28*2**188)


if __name__ == "__main__":
    main()
