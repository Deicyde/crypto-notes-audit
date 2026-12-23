"""Integration tests using the pinned driver and replay kernel on the audit's arithmetic."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

PIN = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
NOTE = Path("notes/000017-index-of-encryption-and-complexity-notes/lean")
HERE = Path(__file__).resolve().parent
FIXTURE = HERE / "fixture"
EXPECTED = ["BoundsReview." + t for t in
            ("exact_endpoints", "linear_bound", "paper_bound", "general_bound")]
CONTROLS = {"the wrong proof", "the theorem restated as True", "the ill-typed definition"}
ORPHAN = "BoundsReview.Unused"
MISSING = "FAIL nothing proves or uses " + ORPHAN
args = argparse.ArgumentParser(description=__doc__)
args.add_argument("source", type=Path)
args.add_argument("--save", type=Path, help="new directory for the full log of each invocation")
opt = args.parse_args()
if not __debug__:
    sys.exit("Run without Python optimization.")
if opt.save:
    opt.save.mkdir(parents=True, exist_ok=False)


def read_pin(name):
    return subprocess.check_output(["git", "--no-replace-objects", "-C", str(opt.source.resolve()),
                                    "show", f"{PIN}:{NOTE / name}"])


def prepare(root):
    shared = root / NOTE
    (shared / "tools").mkdir(parents=True)
    (root / "temp").mkdir()
    for name in ("check.py", "build.py", "tools/Replay.lean", "lean-toolchain"):
        (shared / name).write_bytes(read_pin(name))
    subprocess.run(["git", "init", "-q"], cwd=root, check=True)
    for flags in (["--check"], [], ["--reverse", "--check"]):
        subprocess.run(["git", "apply", *flags, str(HERE / "macos-stack.patch")], cwd=root, check=True)
    for name in ("check.py", "tools/Replay.lean"):
        assert (shared / name).read_bytes() == read_pin(name)
    assert (shared / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.34.1"
    (shared / "projects.json").write_text('{"fixture":"../paper","ranges":"../ranges"}\n')
    paper = shared.parent / "paper"
    shutil.copytree(FIXTURE, paper)
    shutil.copytree(HERE.parent / "arithmetic", shared.parent / "ranges")
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=shared, text=True).strip())
    assert "version 4.34.1" in subprocess.check_output([prefix/"bin/lean", "--version"], text=True)
    lib = subprocess.check_output([prefix/"bin/lean", "--print-libdir"], text=True).strip()
    env = dict(PATH=str(prefix/"bin") + os.pathsep + os.environ["PATH"],
               HOME=str(root), TMPDIR=str(root / "temp") + "/", OUT=str(root / "output"),
               EXTRA_PATH=lib, JOBS="2", PYTHONDONTWRITEBYTECODE="1")
    launch = []
    if sys.platform == "darwin":
        profile = root / "test.sb"
        profile.write_text('(version 1)\n(allow default)\n(deny network*)\n(deny file-write*)\n'
                           '(allow file-write* (subpath ' + json.dumps(str(root)) +
                           ') (literal "/dev/null"))\n')
        launch = ["/usr/bin/sandbox-exec", "-f", str(profile)]
    return shared, paper, env, launch


def invoke(label, code, groups, outcome, coverage, named=None, folder=None, project="fixture"):
    cmd = launch + [sys.executable, "-B", str(HERE / "verdict.py"),
                    str(folder or shared), project, *groups]
    p = subprocess.run(cmd, cwd=root, env=env, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, timeout=240)
    lines = p.stdout.rstrip().splitlines()
    if opt.save:
        (opt.save / (label + ".log")).write_text(p.stdout)
    assert p.returncode == code, p.stdout
    summaries = [line for line in lines if line.startswith("CHECK_RESULT ")]
    assert len(summaries) == 1 and summaries[0] == lines[-1], p.stdout
    got = json.loads(lines[-1].removeprefix("CHECK_RESULT "))
    assert got == dict(project=project, groups=groups, scope="selected" if groups else "project",
                       status=outcome, project_coverage=coverage, exit_code=code), got
    if named is not None:
        assert re.findall(r"^PASS (\S+) : ", p.stdout, re.M) == named, p.stdout
        controls = re.findall(r"^CONTROL (.+) was rejected$", p.stdout, re.M)
        assert len(controls) == 3 and set(controls) == CONTROLS
        assert lines.count("DONE bad=0") == 1
        axioms = re.findall(r"^AXIOMS (.+)$", p.stdout, re.M)
        assert len(axioms) == 1 and set(axioms[0].split()) == {"propext", "Classical.choice", "Quot.sound"}
        assert [x for x in lines if x.startswith("FAIL ")] == ([MISSING] if label == "unused-full" else [])
        keys = re.findall(r"^GROUP main ([0-9a-f]+) passed$", p.stdout, re.M)
        assert len(keys) == 1
    else:
        assert not any(l.startswith("PASS ") for l in lines)
    print(f"{label}: {got['scope']}, {outcome}, coverage={coverage}, exit={code}", flush=True)
    return keys[0] if named is not None else p.stdout


assert hashlib.sha256((FIXTURE / "BoundsReview/Bounds.lean").read_bytes()).hexdigest() == (
    "7fe07082ef92ca1149f50cf309bfb034c275a9e8a7d8a8d969e3ef899ecf30be")
with TemporaryDirectory() as scratch:
    root = Path(scratch).resolve()
    shared, paper, env, launch = prepare(root)
    invoke("ranges", 0, [], "passed", "confirmed",
           ["Applications.linear", "Applications.power", "Applications.transfer"], project="ranges")
    invoke("baseline", 0, [], "passed", "confirmed", EXPECTED)
    with (paper / "BoundsReview/Statements.lean").open("a") as f:
        f.write("\ndef BoundsReview.Unused : Prop := 2 + 2 = 4\n")
    a = invoke("unused-full", 1, [], "failed", "not_confirmed", EXPECTED)
    b = invoke("unused-selected", 0, ["main"], "passed", "not_requested", EXPECTED)
    assert a == b

    # Resolve the coverage failure without deleting or changing any statement.
    with (paper / "BoundsReview/Main.lean").open("a") as f:
        f.write("\ntheorem BoundsReview.two_plus_two : BoundsReview.Unused := rfl\n")
    registry = paper / "project.json"
    config = json.loads(registry.read_text())
    config["checks"]["main"]["theorems"].append("BoundsReview.two_plus_two")
    registry.write_text(json.dumps(config))
    invoke("repaired-full", 0, [], "passed", "confirmed", EXPECTED + ["BoundsReview.two_plus_two"])

    with (paper / "BoundsReview/Main.lean").open("r+") as f:
        old = f.read()
        f.seek(0)
        f.write("import MissingFixtureModule\n" + old)
    early = invoke("missing-module", 1, [], "failed", "not_confirmed")
    assert "MissingFixtureModule" in early
    invoke("missing-driver", 127, [], "launch_error", "not_confirmed", folder=root)
    (root / "check.py").write_text("raise RuntimeError('wrong driver ran')\n")
    rejected = invoke("wrong-driver", 126, [], "wrong_driver", "not_confirmed", folder=root)
    assert "wrong driver ran" not in rejected
    print("Five real checker runs replayed proofs and rejected all three controls each time.")
    print("All eight verdicts matched their process exit codes. No Note 18 replay.")
