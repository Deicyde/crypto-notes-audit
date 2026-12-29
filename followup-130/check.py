"""Reconstruct source-level visibility at the point where each proof is declared.
Run with Python 3.11+ and Lean 4.34.1 (elan). The input is a clean source checkout.
"""

from collections import Counter, defaultdict
from functools import cache
import csv
import hashlib
import io
import json
from pathlib import Path
import re
import subprocess
import sys

if not __debug__:
    raise RuntimeError("Run without -O")
here = Path(__file__).resolve().parent
source = Path(sys.argv[1]).resolve()
pin = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
baseline = "73235d43c32c967e5b6ec936bb2ab32f3e0b7980"
base = "notes/000017-index-of-encryption-and-complexity-notes/lean/"
given = set(
    "Init Std Lean Mathlib Batteries Aesop Qq ProofWidgets Plausible ImportGraph LeanSearchClient Cli".split()
)


def git(root, *args):
    return subprocess.check_output(
        ["git", "--no-replace-objects", "-C", root, *args]
    ).decode()


def frozen(path):
    return git(here, "show", baseline + ":" + path)


def objects():
    for line in git(source, "ls-tree", "-r", pin, "--", "notes").splitlines():
        fields, path = line.split("\t")
        if re.match(r"notes/\d{6}-[^/]+/lean/", path) and 17 <= int(path[6:12]) <= 221:
            yield path, fields.split()[2]


blobs = dict(objects())


def verified(f):
    b = (source / f).read_bytes()
    assert hashlib.sha1(b"blob %d\0" % len(b) + b).hexdigest() == blobs[f], f
    return b


projects = json.loads(verified(base + "projects.json"))
roots = {
    label: str((source / base / p).resolve().relative_to(source)) + "/"
    for label, p in projects.items()
}
ids = {int(p[6:12]): label for label, p in roots.items()}
assert set(ids) == set(range(18, 222))
for name in ("shared", "block-ciphers", "bridges", "common"):
    roots[name] = base + name + "/"
cfg = {k: json.loads(verified(p + "project.json")) for k, p in roots.items()}
reviewed = re.findall(r"^\| \[(\d+) ·", frozen("v1-audit/README.md"), re.M)
target = sorted(set(ids) - set(map(int, reviewed)))
assert len(reviewed) == 74 and len(target) == 130
rows = defaultdict(list)
for r in csv.DictReader(io.StringIO(frozen("results/map-all.tsv")), delimiter="\t"):
    if int(r["Note"]) in target:
        rows[int(r["Note"]), r["Group"]].append(r)

files, modules = {}, {}
for path in sorted(blobs):
    if not path.endswith(".lean"):
        continue
    key = path.split("/")[3] if path.startswith(base) else ids[int(path[6:12])]
    if key not in roots:
        continue
    assert path.startswith(roots[key])
    m = path[len(roots[key]) : -5].replace("/", ".")
    assert (key, m) not in modules
    files[path] = (key, m)
    modules[key, m] = path
    verified(path)
proc = subprocess.run(
    ["lean", "+leanprover/lean4:v4.34.1", "--run", here / "Headers.lean"],
    cwd=source,
    input="".join(f + "\n" for f in files),
    text=True,
    check=True,
    stdout=subprocess.PIPE,
)
imports = {}
for line in proc.stdout.splitlines():
    f, *names = line.split("\t")
    assert f not in imports
    imports[f] = names
assert imports.keys() == files.keys()
for f in files:
    verified(f)


@cache
def visible(k):
    result = {k}
    todo = [k]
    while todo:
        for d in cfg[todo.pop()].get("needs", []):
            if d not in result:
                result.add(d)
                todo.append(d)
    return result


@cache
def resolve(k, m):
    choices = [modules[t, m] for t in visible(k) if (t, m) in modules]
    assert len(choices) == 1, (k, m, choices)
    return choices[0]


edges = {
    f: {resolve(files[f][0], m) for m in names if m.split(".")[0] not in given}
    for f, names in imports.items()
}


def closure(roots):
    seen = set(roots)
    todo = list(seen)
    while todo:
        more = edges[todo.pop()] - seen
        seen.update(more)
        todo.extend(more)
    return seen


@cache
def reach(f):
    return closure([f])


def site(text):
    f, l = text.split("#L")
    assert f in files and int(l) > 0
    return f, int(l)


def accessible(decl, proof):
    # Even a whole-module match does not allow forward references.
    f, i = decl
    h, j = proof
    return i < j if f == h else f in reach(h)


# A test in each direction for an umbrella module with two independent children.
def test():
    old = dict(edges)
    try:
        edges.update({"root": {"A", "B"}, "A": {"C"}, "B": set(), "C": set()})
        assert "B" in reach("root") and not accessible(("B", 1), ("A", 1))
        assert accessible(("C", 1), ("A", 1)) and not accessible(("A", 1), ("C", 1))
        assert not accessible(("A", 9), ("A", 5)) and accessible(("A", 2), ("A", 5))
    finally:
        for key in ("root", "A", "B", "C"):
            del edges[key]
        assert old == edges
        reach.cache_clear()


test()
out = io.StringIO()
write = csv.writer(out, delimiter="\t", lineterminator="\n").writerow
write(
    "note groups theorems steps outside_group_targets outside_project_targets later_in_same_file other_file other_paper_specs expected_control_targets".split()
)
parents = defaultdict(set)
for parent, children in edges.items():
    for child in children:
        parents[child].add(parent)
total = Counter()
excluded = []
for n in target:
    k = ids[n]
    groups = cfg[k]["checks"]
    assert groups.keys() == {g for i, g in rows if i == n}
    proofs, steps, external = [], [], set()
    for g, group in groups.items():
        rs = rows[n, g]
        spec = closure(resolve(k, m) for m in group["statements"])
        root = closure(resolve(k, m) for m in group["modules"])
        for f in spec:
            key, m = files[f]
            assert cfg[key].get("library") or any(
                (m + ".").startswith(p + ".") for p in cfg[key]["trusted"]
            )
            if key in projects and key != k:
                external.add(key)
        for role in ["theorems", "steps"]:
            assert [r["Name"] for r in rs if r["Role"] == role] == group.get(role, [])
        for r in rs:
            p = site(r["Declaration"])
            assert p[0] in root
            if r["Role"] == "theorems":
                s = site(r["Statement"])
                assert s[0] in spec and accessible(s, p), (n, g, r["Name"])
                proofs.append((g, p))
            else:
                steps.append((g, p))
    first = next(iter(groups.values()))["theorems"][:1]
    assert len(first) == 1
    missed, later, other = 0, 0, 0
    for g, decl in steps:
        possible = {group for group, p in proofs if accessible(decl, p)}
        missed += g not in possible
        if not possible:
            same = any(decl[0] == p[0] for _, p in proofs)
            later += same
            other += not same
            excluded.append((n, g, decl, same))
    # Independent reverse search from *step* modules toward importers, ignoring line order.
    # This cross-check uses no ordering within a file and counts registrations with multiplicity.
    relevant = {f for _, (f, _) in proofs}

    def possible_files(module):
        visited = {module}
        todo = [module]
        while todo:
            current = todo.pop()
            if current in relevant:
                return True
            for parent in parents[current] - visited:
                visited.add(parent)
                todo.append(parent)
        return False

    assert other == sum(not possible_files(f) for _, (f, _) in steps)
    line = (
        n,
        len(groups),
        len(proofs),
        len(steps),
        missed,
        later + other,
        later,
        other,
        len(external),
        len(first),
    )
    write(line)
    for a, v in zip(
        "notes groups theorems steps outside_group outside_project later other external controls".split(),
        line,
    ):
        total[a] += 1 if a == "notes" else v
assert (total["theorems"], total["steps"]) == (1974, 5096)
print(out.getvalue(), end="")
print(dict(total), file=sys.stderr)
print(
    "Projects with at least one step in a file outside every named target module closure:",
    len({n for n, g, decl, same in excluded if not same}),
    file=sys.stderr,
)
print(
    "Distinct source sites for those registrations:",
    len({decl for n, g, decl, same in excluded if not same}),
    file=sys.stderr,
)
print(
    "Projects with at least one step outside all named targets:",
    len(set(n for n, *_ in excluded)),
    file=sys.stderr,
)
