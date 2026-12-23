"""Replay the published arithmetic with the Note 17 checker in an isolated project."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

PIN = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
INDEX = "notes/000017-index-of-encryption-and-complexity-notes/lean/"
TOOLS = ("check.py", "build.py", "tools/Replay.lean", "lean-toolchain")
HERE = Path(__file__).resolve().parent
FIXTURE = HERE / "fixture"
EXPECTED = ["BoundsReview." + name for name in
            ("exact_endpoints", "linear_bound", "paper_bound", "general_bound")]
EXPECTED_CONTROL = {"the wrong proof", "the theorem restated as True", "the ill-typed definition"}
EXTRA = "\ndef BoundsReview.Unused : Prop := 2 + 2 = 4\n"
FAILURE = "FAIL nothing proves or uses BoundsReview.Unused"
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("checkout", type=Path)
parser.add_argument("--save", type=Path, help="new directory to retain raw checker transcripts")
args = parser.parse_args()
if not __debug__:
    sys.exit("Use Python without optimization.")
if args.save:
    args.save.mkdir(parents=True, exist_ok=False)


def src(name):
    return subprocess.check_output(["git", "--no-replace-objects", "-C", str(args.checkout.resolve()),
                                    "show", PIN + ":" + INDEX + name])


def setup(root):
    shared = root / "shared"
    (shared / "tools").mkdir(parents=True)
    (root / "temp").mkdir()
    for name in TOOLS:
        data = src(name)
        if name == "build.py" and sys.platform == "darwin":
            # macOS rejects the Linux process stack adjustment. The copy
            # retains the data limit operation and all build/check logic.
            line = b"for limit in (resource.RLIMIT_STACK, resource.RLIMIT_DATA):"
            assert data.count(line) == 1
            data = data.replace(line, b"for limit in (resource.RLIMIT_DATA,):")
        (shared / name).write_bytes(data)
    assert (shared / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.34.1"
    for name in ("check.py", "tools/Replay.lean"):
        assert (shared / name).read_bytes() == src(name)
    (shared / "projects.json").write_text('{"fixture":"../paper"}\n')
    shutil.copytree(FIXTURE, root / "paper")
    lean = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=shared, text=True).strip())
    assert "version 4.34.1" in subprocess.check_output([lean/"bin/lean", "--version"], text=True)
    lib = subprocess.check_output([lean/"bin/lean", "--print-libdir"], text=True).strip()
    env = dict(PATH=str(lean/"bin") + os.pathsep + os.environ["PATH"],
               HOME=str(root), TMPDIR=str(root / "temp") + "/", OUT=str(root / "output"),
               EXTRA_PATH=lib, JOBS="2", PYTHONDONTWRITEBYTECODE="1")
    prefix = []
    if sys.platform == "darwin":
        profile = root / "readonly.sb"
        profile.write_text('(version 1)\n(allow default)\n(deny network*)\n(deny file-write*)\n'
                           '(allow file-write* (subpath ' + json.dumps(str(root)) +
                           ') (literal "/dev/null"))\n')
        prefix = ["/usr/bin/sandbox-exec", "-f", str(profile)]
    return shared, env, prefix


def check(name, expression, expected_exit):
    cmd = prefix + [sys.executable, "-B", "check.py", "fixture"] + expression
    proc = subprocess.run(cmd, cwd=shared, env=env, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, timeout=240)
    text = proc.stdout
    if args.save:
        (args.save / (name + ".log")).write_text(text + f"PROCESS EXIT {proc.returncode}\n")
    passed = re.findall(r"^PASS (\S+) : ", text, re.M)
    controls = re.findall(r"^CONTROL (.+) was rejected$", text, re.M)
    groups = re.findall(r"^GROUP main ([a-f0-9]+) passed$", text, re.M)
    errors = re.findall(r"^FAIL .+$", text, re.M)
    axioms = re.findall(r"^AXIOMS (.+)$", text, re.M)
    if (proc.returncode != expected_exit or passed != EXPECTED or len(groups) != 1 or
            len(controls) != 3 or set(controls) != EXPECTED_CONTROL or "CONTROL FAILED" in text or
            len(axioms) != 1 or set(axioms[0].split()) != {"propext", "Classical.choice", "Quot.sound"} or
            text.splitlines().count("DONE bad=0") != 1 or errors != ([FAILURE] if expected_exit else [])):
        sys.exit(f"Unexpected result in {name}, exit {proc.returncode}\n{text}")
    print(f"{name}: four named proofs, three controls rejected, standard axioms, "
          f"DONE bad=0, group passed, exit {proc.returncode}", flush=True)
    if expected_exit:
        print(FAILURE, flush=True)
    return groups[0]


digest = hashlib.sha256((FIXTURE/"BoundsReview/Bounds.lean").read_bytes()).hexdigest()
assert digest == "7fe07082ef92ca1149f50cf309bfb034c275a9e8a7d8a8d969e3ef899ecf30be"
print("Upstream", PIN, "Lean 4.34.1")
print("Audit arithmetic SHA256", digest)
with tempfile.TemporaryDirectory() as work:
    root = Path(work).resolve()
    shared, env, prefix = setup(root)
    check("baseline", [], 0)
    with (root / "paper/BoundsReview/Statements.lean").open("a") as f:
        f.write(EXTRA)
    full = check("extra-full", [], 1)
    group = check("extra-group", ["main"], 0)
    assert full == group
    print("Both runs with the unused statement reported the same group identifier.")
    print("Fixture only. No Note 18 proof was replayed.")
