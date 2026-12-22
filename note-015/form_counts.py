"""Recount note 15's x86 control pairs and Arm test lists without hardware.

Usage: python3 form_counts.py path/to/notes/000015-processor-model
The two source programs invoked are the note's x86/mutate.py and a64/lattice.py.
"""
from collections import Counter
from pathlib import Path
import re
import subprocess
import sys

note = Path(sys.argv[1]).resolve()
x86, arm = note / "test/x86", note / "test/a64"
read = lambda path: path.read_text().splitlines()
run = lambda *args: subprocess.check_output([sys.executable, *args], text=True).splitlines()

# Note 15 test/run.sh lines 10-11 and 30. The controls use the checked-in
# list by default. The shell excludes unchanged lines from its missed list.
original = read(x86 / "used.txt")
control = run(x86 / "mutate.py", x86 / "used.txt")
assert len(original) == len(control) == 1907
same = [(n, a) for n, (a, b) in enumerate(zip(original, control), 1) if a == b]
# Verify that the fallback is determined by the absence of a candidate,
# independently of the seeded random choice between valid candidates.
def shape(form):
    ops = form.split(" ", 1)[-1]
    return re.sub(r"\d+", "", re.sub(r"[^ ,]*\([^)]*\)", "M", ops))

groups = {}
for form in original:
    groups.setdefault(shape(form), set()).add(form.split()[0])
forced = [(n, a) for n, a in enumerate(original, 1) if len(groups[shape(a)]) == 1
          and not re.search(r"mm\d+|%k\d|\$\d+|\{z\}", a)]
assert same == forced and len(same) == 110
print(f"x86 control: {len(original)} input lines, {len(original)-len(same)} changed, {len(same)} identical")
print("Example unchanged rows in test/x86/used.txt:", [s for s in same if s[0] in (32,147)])
log = read(note / "results/processors.txt")
assert "== Ice Lake" in log[28]
row = log[33]
assert "1907 run, 0 absent, 76 without a meaning" in row and row.endswith("1696 differ")
missed = [s.strip().removeprefix("not seen: ") for s in log[34:59] if s.strip().startswith("not seen: ")]
assert len(missed) == 25
changed_pairs = {f"{a} -> {b}" for a,b in zip(original, control) if a != b}
assert set(missed) <= changed_pairs
assert len(same) + 1696 + 76 + len(missed) == len(original)
print("Ice Lake: 1696 differing + 76 unmodeled + 25 listed misses + 110 unchanged = 1907")

# The 'used' and 'more' runs use the same vector mode. Two additional
# runs use a specified vector length and a parser for arbitrary lengths.
# Keep those modes distinct, then count exact text independently of mode.
sve = lambda s: re.search(r" [{]?[zp][0-9]", s)
used = read(arm / "used.txt")
hand = read(arm / "hand.txt")
lattice = run(arm / "lattice.py")
base = [s for s in used if not sve(s)]
more = hand + lattice
specific = read(arm / "sve.txt") + [s for s in hand if re.search(r" [vqd][0-9]", s)]
any_vl = [s for s in used if sve(s)] + read(arm / "any.txt")
assert [len(lst) for lst in (base, more, specific, any_vl)] == [1975, 2859, 796, 32]
assert len(set(base)) == 1975 and len(set(more)) == 2829
assert len(set(base) & set(more)) == 263
assert len(set(base + more)) == 4541
text = base + more + specific + any_vl
assert len(text) == 5662 and len(set(text)) == 4826
by_mode = sum(len(set(lst)) for lst in (base + more, specific, any_vl))
assert by_mode == 5369
example = "addhn v1.4h, v2.4s, v3.4s"
assert used[159] == hand[553] == lattice[787] == example and text.count(example) == 4
print("Arm default mode: 4834 listed, 4541 distinct. 30 internal repeats in more, 263 shared with used.")
print("Arm all four lists: 5662 entries, 5369 distinct (mode, text) pairs, 4826 distinct text lines.")
print("Exact assembly text by multiplicity:", sorted(Counter(Counter(text).values()).items()))
print("Four occurrences:", example)
print("These are list counts. Repeated tests may check different initial states or vector modes.")
