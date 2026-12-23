"""Compare the printed Lean statement of Note 18, Theorem 10.2, to Git blobs."""
import argparse
from difflib import unified_diff
from pathlib import Path
import re
import subprocess

PIN = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
NOTE = "notes/000018-pke-from-three-xors/"
PAPER = NOTE + "lean/ThreeXors/Paper/"
SHARED = ("notes/000017-index-of-encryption-and-complexity-notes/"
          "lean/shared/Shared/Cryptography/Definitions/")
# Name, source module, inclusive line range. Only the theorem omits its proof.
SOURCE = [
    ("AtSize", SHARED + "Levels", 25, 25),
    ("Polynomially", SHARED + "Levels", 28, 28),
    ("localFunction", SHARED + "LocalFunctions", 25, 25),
    ("CCAEncryptionExists", SHARED + "Encryption", 90, 92),
    ("triSumAnd", PAPER + "Definitions", 32, 32),
    ("outputs", PAPER + "Definitions", 38, 38),
    ("AtPowersOfTwo", PAPER + "Definitions", 26, 27),
    ("HardToInvert", PAPER + "Definitions", 47, 48),
    ("AlmostPerfectObfuscationExists", PAPER + "Definitions", 54, 58),
    ("Exponentially", PAPER + "Definitions", 23, 23),
    ("GivesPublicKeys", PAPER + "Definitions", 62, 64),
    ("MainTheorem", PAPER + "Statements", 12, 12),
    ("main_theorem", PAPER + "Main", 53, 53),
]
GLYPHS = {
    r"\mathbb N": "ℕ", r"\to": "→", r"\forall^{\mathtt f}": "∀ᶠ",
    r"\forall": "∀", r"\cdot": "·", r"\exists": "∃", r"\wedge": "∧",
    r"\varepsilon": "ε", r"\times": "×", r"\rho": "ρ", r"\ne": "≠",
    r"\le": "≤", r"\approx": "≈",
}


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def printed(tex):
    require(tex.count(r"\begin{alltt}") == tex.count(r"\end{alltt}") == 1,
            "Expected one displayed Lean statement")
    block = tex.split(r"\begin{alltt}")[1].split(r"\end{alltt}")[0]
    block, n = re.subn(r"^\\textrm\{\\emph\{[^{}]+\}\}$", "", block, flags=re.M)
    require(n == 4, "Unexpected figure headings")
    ending = r" := \(\dots\)"
    require(block.rstrip().endswith(ending), "Missing proof ellipsis")
    block = block.rstrip()[:-len(ending)]
    for tex_name, char in GLYPHS.items():
        block = block.replace(r"\(" + tex_name + r"\)", char)
    block = block.replace(r"\{", "{").replace(r"\}", "}")
    require("\\" not in block, "Unrecognized TeX markup")
    parts = re.split(r"(?=^(?:def|abbrev|theorem) )", block, flags=re.M)
    require(not parts[0].strip() and len(parts) == len(SOURCE) + 1,
            "Extra or missing declaration")
    return parts[1:]


def compare(root):
    def read(path):
        return subprocess.check_output(
            ["git", "--no-replace-objects", "-C", str(root), "show", PIN + ":" + path]
        ).decode("utf-8")

    print("Upstream", PIN)
    fig = printed(read(NOTE + "tex/proof/theorem.tex"))
    for item, (name, module, start, end) in zip(fig, SOURCE):
        lines = read(module + ".lean").splitlines()
        src = "\n".join(lines[start-1:end])
        if name == "main_theorem":
            src, sep, _ = src.partition(" :=")
            require(sep, "Missing theorem body separator")
        else:
            require(not lines[end].strip(), "Possible truncated definition " + name)
        require(src.split()[1] == name, "Source line mismatch " + name)
        a, b = (" ".join(text.split()) for text in (item, src))
        require(a == b, "\n".join(unified_diff([a], [b], "figure", "source")))
        print(f"match  {name:<34} {module.rsplit('/', 1)[1]}.lean:{start}-{end}")
    print("12 definitions or abbreviations and 1 theorem header matched.")
    print("Text comparison only. No elaboration or proof replay.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("clone", type=Path)
    compare(parser.parse_args().clone)
