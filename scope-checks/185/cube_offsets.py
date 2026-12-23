"""Check the nonzero corner labels in note 185. Python 3.10+, no packages.

Pass the path of the pinned upstream checkout. This is a calculation of the
special case t = 0 of cubeMap, not an execution of the full Lean development.
"""
from collections import Counter
from pathlib import Path
import sys


def check_source(source):
    root = source / "notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection"
    cube = (root / "Parity/Cubes.lean").read_text()
    for fragment in [
        "def corner : Fin 255 ≃ {ν : Fin 8 → ZMod 2 // ν ≠ 0}",
        "toFun ν := ((τ ν * t) • h, ∑ i, ν i • p i)",
        "let t ← unif F",
        "let p ← unif (Fin 8 → Quad (Fin 4 → F))",
        "return fun c => cubeMap τ t h p (corner c)",
    ]:
        assert fragment in cube, fragment
    assert "fun i c => E.var i + z i c" in (root / "Parity/Scattering.lean").read_text()
    assert "scatter (cube τ H) (firstSystem S)" in (root / "Parity.lean").read_text()


def offsets(rank):
    # t=0 forces the first component to zero for every τ and h. Pick p_0,...,p_7
    # to be 'rank' independent linear forms followed by zero forms. Linear forms
    # belong to Q. A mask records their coefficients, with XOR as vector addition.
    forms = [1 << i if i < rank else 0 for i in range(8)]
    for label in range(1, 1 << 8):
        second = 0
        for i, form in enumerate(forms):
            if label & (1 << i):
                second ^= form
        yield (0, second)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python with assertions enabled.")
    check_source(Path(sys.argv[1]))
    print("rank  labels  distinct_addresses  original_reads  others_read_oddly")
    for r in range(9):
        counts = Counter(offsets(r))
        original = (0, 0)
        others = sum(n % 2 for x, n in counts.items() if x != original)
        assert counts.total() == 255
        assert counts[original] == 2 ** (8 - r) - 1
        assert len(counts) == (2 ** r if r < 8 else 255)
        assert others == (0 if r < 8 else 255)
        print(f"{r:4}  {counts.total():6}  {len(counts):18}  {counts[original]:14}  {others:17}")
    for original_bit in (0, 1):
        value = 0
        for address in offsets(0):
            assert address == (0, 0)
            value ^= original_bit
        assert value == original_bit
        print(f"Zero map: original bit {original_bit}, XOR of 255 reads {value}.")
