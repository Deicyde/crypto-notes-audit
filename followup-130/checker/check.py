"""Test coverage semantics in the Note 17 checker on a synthetic arithmetic project."""

from pathlib import Path
import argparse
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
FIXTURE = HERE.parents[1] / "goldreich-verification" / "fixture"
EXPECTED = [
    "BoundsReview." + name
    for name in ("exact_endpoints", "linear_bound", "paper_bound", "general_bound")
]
EXPECTED_CONTROL = {
    "the wrong proof",
    "the theorem restated as True",
    "the ill-typed definition",
}
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("checkout", type=Path)
parser.add_argument(
    "--save", type=Path, help="new directory to retain raw checker transcripts"
)
args = parser.parse_args()
if not __debug__:
    sys.exit("Use Python without optimization.")
if args.save:
    args.save.mkdir(parents=True, exist_ok=False)


def src(name):
    return subprocess.check_output(
        [
            "git",
            "--no-replace-objects",
            "-C",
            str(args.checkout.resolve()),
            "show",
            PIN + ":" + INDEX + name,
        ]
    )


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
    lean = Path(
        subprocess.check_output(
            ["lean", "--print-prefix"], cwd=shared, text=True
        ).strip()
    )
    assert "version 4.34.1" in subprocess.check_output(
        [lean / "bin/lean", "--version"], text=True
    )
    lib = subprocess.check_output(
        [lean / "bin/lean", "--print-libdir"], text=True
    ).strip()
    env = dict(
        PATH=str(lean / "bin") + os.pathsep + os.environ["PATH"],
        HOME=str(root),
        TMPDIR=str(root / "temp") + "/",
        OUT=str(root / "output"),
        EXTRA_PATH=lib,
        JOBS="2",
        PYTHONDONTWRITEBYTECODE="1",
    )
    prefix = []
    if sys.platform == "darwin":
        profile = root / "readonly.sb"
        profile.write_text(
            "(version 1)\n(allow default)\n(deny network*)\n(deny file-write*)\n"
            "(allow file-write* (subpath "
            + json.dumps(str(root))
            + ') (literal "/dev/null"))\n'
        )
        prefix = ["/usr/bin/sandbox-exec", "-f", str(profile)]
    return shared, env, prefix


def check(name, has_arg, list_step):
    spec = root / "paper" / "BoundsReview" / "Statements.lean"
    answer = (
        "def BoundsReview.Test (n : Nat) : Prop := n + 1 = n"
        if has_arg
        else "def BoundsReview.Test : Prop := (1 : Nat) = 0"
    )
    spec.write_text(
        (FIXTURE / "BoundsReview" / spec.name).read_text() + "\n" + answer + "\n"
    )
    stmt = (
        "(n : Nat) : ¬ Test n := by unfold Test; omega"
        if has_arg
        else ": ¬ Test := by unfold Test; decide"
    )
    (spec.parent / "Separate.lean").write_text(
        "import BoundsReview.Statements\nnamespace BoundsReview\ntheorem negative "
        + stmt
        + "\nend BoundsReview\n"
    )
    manifest = json.loads((FIXTURE / "project.json").read_text())
    group = manifest["checks"]["main"]
    group["modules"].append("BoundsReview.Separate")
    group["steps"] = ["BoundsReview.negative"] if list_step else []
    (root / "paper" / "project.json").write_text(json.dumps(manifest))
    cmd = prefix + [sys.executable, "-B", "check.py", "fixture"]
    p = subprocess.run(
        cmd,
        cwd=shared,
        env=env,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        timeout=240,
    )
    if args.save:
        (args.save / (name + ".log")).write_text(
            p.stdout + f"PROCESS EXIT {p.returncode}\n"
        )
    lines = p.stdout.splitlines()
    passed = re.findall(r"^PASS (\S+) : ", p.stdout, re.M)
    controls = re.findall(r"^CONTROL (.+) was rejected$", p.stdout, re.M)
    errors = [row for row in lines if row.startswith("FAIL ")]
    ok = has_arg and list_step
    assert p.returncode == (0 if ok else 1), p.stdout
    assert passed == EXPECTED and lines.count("DONE bad=0") == 1, p.stdout
    assert len(controls) == 3 and set(controls) == EXPECTED_CONTROL
    assert errors == (
        [] if ok else ["FAIL nothing proves or uses BoundsReview.Test"]
    ), p.stdout
    assert len(
        [x for x in lines if x.startswith("PROOF-ONLY BoundsReview.negative ")]
    ) == int(list_step)
    print(
        f"{name}: named=4, listed step={int(list_step)}, rejected controls=3, uncovered={len(errors)}, exit={p.returncode}"
    )


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp).resolve()
    shared, env, prefix = setup(root)
    for arg in [True, False]:
        for listed in [True, False]:
            check(
                ("predicate" if arg else "closed")
                + ("-listed" if listed else "-unlisted"),
                arg,
                listed,
            )
