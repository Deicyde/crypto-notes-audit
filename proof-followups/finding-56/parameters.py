"""Integer arithmetic for finding 56. Optional argument: upstream Note 211 directory."""
if not __debug__:
    raise RuntimeError("Run without Python optimization.")

from pathlib import Path
import re
import sys


def cases():
    checked = 0
    for k in range(2, 129):
        d = k - 1
        ratio = d**2 * 2**(d+5)
        threshold = 4**(k*k)
        # Use the paper's one-based exponent and compare to Lean's zero-based one.
        tail = 0
        for i in reversed(range(d)):
            B = 2 * ratio**(d - (i+1))
            assert B == 2 * ratio**max(0, d-1-i)
            assert B % 2 == 0 and 2 <= B
            assert 64 * (2*B) <= threshold
            # eta = 1/(d*2^(d+2)). The entry degree is bounded by the tail.
            assert 4*d*tail*(d*2**(d+2)) <= B
            assert B + tail <= 2*B
            tail += B
            checked += 1
        assert 2**(2*k*k) == threshold
        # Include both factors for changing the field in the main proof.
        c = 2*k*k
        assert c**(d-1) * c * d * 2**(d+2) <= (2*k)**(2*k)
        if k <= 5:
            print(f"k={k}, largest 2B={4*ratio**(d-1)}, threshold={threshold}")
    print(f"Checked {checked} steps for k=2 through 128.")
    assert 64 * 4 == 4**4
    print("Equality at k=2 over an extension of the two-element field: 64 * 4 = 256.")
    print("For k=2 over a four-element base field: 2B=4, extension size =", 4**8)


def source_occurrences(note):
    """Textual safeguards only. No Lean proof dependency inference."""
    root = note / "lean" / "PartitionRank"
    expected = {
        "solutions_nearly_fill": {"Solutions/BoundedDegree.lean:109", "Halving/Construction.lean:93"},
        "le_finrank_solutions": {"Solutions/BoundedDegree.lean:84", "Solutions/BoundedDegree.lean:130"},
        "prank_le_of_large": {"Finish/Repeat.lean:28", "Finish/Repeat.lean:61",
                              "Finish/Multiplication.lean:187", "Main.lean:24"},
    }
    found = {name: set() for name in expected}
    for f in root.rglob("*.lean"):
        for i, line in enumerate(f.read_text().splitlines(), 1):
            for key in found:
                if re.search(r"\b" + key + r"\b", line):
                    found[key].add(f"{f.relative_to(root)}:{i}")
    assert found == expected, found
    upstream = (root / "Halving/Degrees.lean").read_text().splitlines()
    local = Path(__file__).with_name("Room.lean").read_text().splitlines()
    for line in (15, 18):
        assert upstream[line-1].replace("ℕ", "Nat") in local
    for key, results in found.items():
        print(key, *sorted(results))
    print("Pinned degree definitions and textual references agree.")


if __name__ == "__main__":
    cases()
    if len(sys.argv) == 2:
        source_occurrences(Path(sys.argv[1]))
