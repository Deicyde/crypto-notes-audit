"""Check pinned links, local reports and independent replays. No network is used."""

import argparse
from collections import Counter
import csv
from difflib import unified_diff
from functools import cache
import hashlib
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import unquote

if not __debug__:
    raise RuntimeError("Run without -O")
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("source", type=Path, help="upstream source checkout")
parser.add_argument(
    "--full",
    action="store_true",
    help="also parse all imports and rerun the four synthetic project controls",
)
args = parser.parse_args()
source = args.source.resolve()
here = Path(__file__).resolve().parent
pin = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
prior = "73235d43c32c967e5b6ec936bb2ab32f3e0b7980"
prefix = f"https://github.com/anthropics/crypto-notes/blob/{pin}/"
previous = f"https://github.com/Deicyde/crypto-notes-audit/blob/{prior}/"


def git(root, *args):
    return subprocess.check_output(["git", "--no-replace-objects", "-C", root, *args])


tracked = {
    path: fields.split()[2]
    for line in git(source, "ls-tree", "-r", pin, "--", "notes").decode().splitlines()
    for fields, path in [line.split("\t")]
}


@cache
def lines(name):
    obj = (source / name).read_bytes()
    assert hashlib.sha1(b"blob %d\0" % len(obj) + obj).hexdigest() == tracked[name], (
        name
    )
    return len(obj.splitlines())


def compare(output, expected):
    text = expected.read_bytes()
    if output != text:
        raise ValueError(
            str(expected)
            + "\n"
            + "".join(
                unified_diff(
                    text.decode().splitlines(True), output.decode().splitlines(True)
                )
            )[:1200]
        )


numbers = {
    int(x["note"])
    for x in csv.DictReader(
        (here / "projects.tsv").read_text().splitlines(), delimiter="\t"
    )
}
assert len(numbers) == 130
reviews = {
    int(p.parent.name): p for p in sorted(here.glob("[0-9][0-9][0-9]/Review.md"))
}
assert reviews.keys() <= numbers
for n, p in reviews.items():
    assert f"# Note {n} " in p.read_text().splitlines()[0], p
pinned, local = 0, 0
docs = sorted(here.rglob("*.md"))
for path in docs:
    s = path.read_text()
    assert not re.search(r"(/Users/|/private/var/|\]\(@)", s), path
    refs = dict(re.findall(r"(?m)^\[([^\]]+)\]:\s*(\S+)", s))
    for name in re.findall(r"\[[^\]\n]+\]\[([^\]\n]+)\]", s):
        assert name in refs, (path, name)
    urls = list(refs.values()) + re.findall(r"\]\(([^)\s]+)\)", s)
    for url in urls:
        target, _, fragment = unquote(url).partition("#")
        if target.startswith(prefix):
            name = target[len(prefix) :]
            length = lines(name)
            if fragment:
                match = re.fullmatch(r"L(\d+)(?:-L(\d+))?", fragment)
                assert (
                    match and 1 <= int(match[1]) <= int(match[2] or match[1]) <= length
                ), (path, url, length)
            pinned += 1
        elif target.startswith(previous):
            git(here, "cat-file", "-e", prior + ":" + target[len(previous) :])
        elif target.startswith("https://"):
            raise ValueError((path, url))
        else:
            full = (path.parent / target).resolve()
            assert full.is_relative_to(here.parent) and full.exists(), (path, url)
            local += 1
print(
    f"Reports {len(reviews)}, source references {pinned}, distinct source files {lines.cache_info().currsize}, local references {local}",
    flush=True,
)
index = (here / "README.md").read_text()
table = list(
    csv.DictReader((here / "projects.tsv").read_text().splitlines(), delimiter="\t")
)
entries = re.findall(r"^\| (\d+) \| ([A-Za-z ]+) \| ([^|]+) \| (.+?) \|$", index, re.M)
assert [int(n) for n, *_ in entries] == sorted(numbers)
counts = Counter()
for i, ((num, kind, what, detail), row) in enumerate(
    zip(entries, table, strict=True), 2
):
    n = int(num)
    counts[kind] += 1
    assert int(row["note"]) == n
    assert detail == f"[{row['theorems']} / {row['steps']}](projects.tsv#L{i})"
    if n in reviews:
        assert kind != "Imports only" and f"({n:03}/Review.md)" in what
    else:
        assert kind == "Imports only" and what == "Main claim unassessed"
assert {
    k: int(v) for k, v in re.findall(r"^\| ([A-Za-z ]+) \| (\d+) \|", index, re.M)
} == counts
print("Scope totals", dict(sorted(counts.items())), flush=True)
commands = []
for n, p in sorted(reviews.items()):
    d = p.parent
    for file in sorted(d.iterdir()):
        if file.suffix == ".py":
            command = [sys.executable, "-B", file.name]
            if n == 90:
                command.append(source)
        elif file.suffix == ".lean":
            command = ["lean", "+leanprover/lean4:v4.34.1", file.name]
        else:
            continue
        commands.append((file, command))
assert {file.parent for file, _ in commands} == {p.parent for p in reviews.values()}
expected_logs = [
    file.with_suffix(".log").relative_to(here).as_posix() for file, _ in commands
]
assert len(set(expected_logs)) == len(commands)
assert set(expected_logs) == {
    p.relative_to(here).as_posix() for p in here.glob("???/*.log")
}
for file, command in commands:
    compare(
        subprocess.check_output(command, cwd=file.parent, timeout=240),
        file.with_suffix(".log"),
    )
print(
    "Matched output from",
    sum(p.suffix == ".py" for p, _ in commands),
    "Python checks and",
    sum(p.suffix == ".lean" for p, _ in commands),
    "standalone Lean files.",
    flush=True,
)
if args.full:
    run = subprocess.run(
        [sys.executable, "-B", "check.py", source],
        cwd=here,
        check=True,
        capture_output=True,
        timeout=600,
    )
    compare(run.stdout, here / "projects.tsv")
    compare(run.stderr, here / "header-check.log")
    compare(
        subprocess.check_output(
            [sys.executable, "-B", "check.py", source],
            cwd=here / "checker",
            timeout=600,
        ),
        here / "checker/check.log",
    )
    print(
        "Matched all 130 project rows, aggregate counts and four checker experiments."
    )
