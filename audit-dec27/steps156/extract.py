"""Assemble the pinned proof twice, first unchanged and then with point-dependent queries."""
import pathlib
import subprocess
import sys

pin = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
root = pathlib.Path(sys.argv[1]).resolve()
here = pathlib.Path(__file__).resolve().parent
shared = "notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/"
ma = "notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/"


def git(*args):
    return subprocess.check_output(["git", "-C", root, *args], text=True)


def read(path, *ranges):
    lines = git("show", pin + ":" + path + ".lean").splitlines()
    return "\n".join(line for lo, hi in ranges for line in lines[lo-1:hi])


if git("rev-parse", "HEAD").strip() != pin:
    raise SystemExit("wrong source pin")
print("""import Shared.Algebra.Codes.Defs
import Shared.Algebra.MvPolynomial.Basic
import Shared.Algebra.Polynomial.Roots
import Shared.Probability.Basic
import Shared.Complexity.Boolean.Compose
""")
# The code membership and restriction lemmas used by the complete line test.
print("section\nopen Finset Matrix")
print(read(shared + "Algebra/Codes/Basic", (60, 73)))
print("end LinearCode")
print(read(shared + "Algebra/Codes/ReedSolomon", (8, 41)))
print("end LinearCode\nend")
print(read(shared + "Algebra/MvPolynomial/Lines", (5, 14), (22, 31), (63, 70)))
print("end")
print(read(ma + "Family", (10, 12), (16, 28), (32, 35)))
print("end MALowerBound\nend")
print(read(ma + "Protocol/LineTest", (17, None)))
print("end")
print((here / "Choice.lean").read_text())
# Keep the original IsPolynomial, pr_agree_le and shared dependencies.
body = read(ma + "Protocol/LineTest", (40, None))
for old, new in [
    ("namespace Step", "namespace Rule"),
    ("end Step", "end Rule"),
    ("Step M", "Rule F M"),
    ("Step.isPolynomial_line", "Rule.isPolynomial_line"),
    ("s.left.apply p", "s.left p"),
    ("s.right.apply p", "s.right p"),
    ("end MALowerBound", "end MALowerBound.Dynamic"),
]:
    if old not in body:
        raise SystemExit("missing source pattern " + old)
    body = body.replace(old, new)
print(body)
print("end")
print((here / "Bridge.lean").read_text())
