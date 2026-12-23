"""Count source import closures for Note 18. Python 3.11+, Git, no Lean execution."""
from collections import Counter
from functools import cache
from pathlib import Path
import argparse
import json
import re
import subprocess
import tomllib

PIN = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
NOTE = "pke-from-three-xors"
INDEX = "notes/000017-index-of-encryption-and-complexity-notes"
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("checkout", type=Path)
args = parser.parse_args()
if not __debug__:
    raise RuntimeError("Do not run with Python optimization.")
root = args.checkout.resolve()
index = root / INDEX
base = index / "lean"


def git(*argv):
    return subprocess.check_output(["git", "--no-replace-objects", "-C", str(root), *argv]).decode().strip()


def load(path):
    return json.loads(path.read_text(encoding="utf-8"))


assert git("rev-parse", "HEAD") == PIN, "Check out the pinned revision"
check = [INDEX, "notes/000018-pke-from-three-xors",
         "notes/000053-pke-from-lpn-beyond-alekhnovich", "notes/000068-pke-from-plain-minrank"]
assert not git("status", "--porcelain", "--untracked-files=no", "--", *check), "Use clean sources"
files = set(git("ls-files", "--", *check).splitlines())
locations = load(base / "projects.json")
libraries = tomllib.loads((index / "lakefile.toml").read_text(encoding="utf-8"))["lean_lib"]
by_folder = {(index / lib["srcDir"]).resolve(): lib["name"] for lib in libraries}


# In build.py a project's needs give its search path. Projects may refer
# to one another. They need not create a cycle of Lean module imports.
@cache
def project(name):
    path = (base / locations.get(name, name)).resolve()
    assert (path / "project.json").relative_to(root).as_posix() in files
    return path, by_folder[path], load(path / "project.json")


@cache
def visible(name):
    names = [name]
    for current in names:
        for dependency in project(current)[2].get("needs", []):
            if dependency not in names:
                names.append(dependency)
    return tuple(names)


names = visible(NOTE)
owners = {project(n)[1]: n for n in names}
assert len(names) == len(owners)
groups = project(NOTE)[2]["checks"]
assert groups["main"]["theorems"][0] == "ThreeXors.Paper.main_theorem"
assert groups["main"]["modules"][0] == "ThreeXors.Paper.Main"
assert groups["main"]["statements"][0] == "ThreeXors.Paper.Statements"
print("Revision", PIN)
print("Visible project roots in search order:", ", ".join(owners))
print("Direct needs:", ", ".join(project(NOTE)[2]["needs"]))


@cache
def imports(module):
    owner = owners[module.partition(".")[0]]
    file = project(owner)[0].joinpath(*module.split(".")).with_suffix(".lean")
    assert file.relative_to(root).as_posix() in files, module
    # These pinned sources use one plain import per line, in an initial
    # block. Fail if import-like lines occur beyond it or have other syntax.
    found = []
    header = True
    with file.open(encoding="utf-8") as stream:
        for line in stream:
            line = line.strip()
            if not line or line.startswith("--"):
                continue
            if re.match(r"(?:(?:private|public|meta)\s+)*(?:import|module|prelude)\b", line):
                entry = re.fullmatch(r"import ([A-Za-z0-9_.]+)(?:\s*--.*)?", line)
                assert entry and header, (module, line)
                child = entry[1]
                other = child.partition(".")[0]
                if other in owners:
                    assert owners[other] in visible(owner), (module, child)
                else:
                    assert other in {"Init", "Std", "Lean", "Mathlib"}, (module, child)
                found.append(child)
            else:
                header = False
    return tuple(found)


def closure(starts, allowed=owners):
    complete, active = set(), set()

    def visit(name):
        if name in complete or name.partition(".")[0] not in allowed:
            return
        assert name not in active, "Module import cycle " + name
        active.add(name)
        for dep in imports(name):
            visit(dep)
        active.remove(name)
        complete.add(name)

    for name in starts:
        visit(name)
    return complete


def report(label, mods):
    counts = Counter(m.partition(".")[0] for m in mods)
    print(f"{label:<24}", *(f"{counts[n]:>18}" for n in owners), f"{len(mods):>8}")
    return mods


def targets(group):
    return groups[group]["modules"] + groups[group]["statements"]


folder = project(NOTE)[0].relative_to(root).as_posix() + "/"
all_paper = {f[len(folder):-5].replace("/", ".") for f in files
             if f.startswith(folder) and f.endswith(".lean")}
print("Counts include input modules. External Lean and Mathlib modules are excluded.")
print(f"{'Starting scope':<24}", *(f"{n:>18}" for n in owners), f"{'Total':>8}")
intro = report("Headline statement", closure(["ThreeXors.Paper.Statements"]))
main = report("Headline proof file", closure(["ThreeXors.Paper.Main"]))
main_group = report("main group", closure(targets("main")))
general = report("general group", closure(targets("general")))
quantum = report("quantum group", closure(targets("quantum")))
kinder = report("kinder group", closure(targets("kinder")))
all_groups = [m for key in groups for m in targets(key)]
full = report("Whole project check", closure([*all_groups, *sorted(all_paper)]))
report("main statements", closure(groups["main"]["statements"]))
report("All statement groups", closure(m for g in groups.values() for m in g["statements"]))
assert intro < main <= main_group <= full
assert "ThreeXors.InFull" in main and len(intro) == 16
partial = closure(["ThreeXors.Paper.Main"], {"ThreeXors", "Shared"})
paper_partial = partial & all_paper
paper_full = main & all_paper
assert (len(paper_partial), len(paper_full)) == (664, 665)
route = ["ThreeXors.Paper.Main", "ThreeXors.Paper.Translation.Conclusions",
         "Bridges.ThreeXors.Conclusions", "ThreeXors.Definitions.QuasiPolynomial"]
assert paper_full - paper_partial == {route[-1]}
assert all(end in imports(start) for start, end in zip(route, route[1:]))
print("Note 18 files following only ThreeXors and Shared:", len(paper_partial))
print("Note 18 files following all project imports:", len(paper_full))
print("Additional file via", " -> ".join(route))
assert (len(main), len(main_group), len(full)) == (977, 1078, 1408)
assert not any(m.startswith(("ThreeXors.Paper.General.", "ThreeXors.KinderWorld",
                             "BeyondAlekhnovich.", "PlainMinRank.")) for m in main)
assert "ThreeXors.Paper.General.Statements" in general
assert "BeyondAlekhnovich.Definitions" in kinder
other_note = {m for m in full if m.startswith("BeyondAlekhnovich.")}
assert len(other_note) == 65 and other_note <= kinder
assert not other_note & (general | main_group | quantum)
assert not any(m.startswith("PlainMinRank.") for m in full)
print("Extra Note 18 modules checked by the default run beyond the four group closures:",
      len(all_paper - closure(all_groups)))
print("Headline proof file includes the statement, with no Paper.General or KinderWorld modules.")
print("Imports from Note 18 into Note 53:")
for module in sorted(all_paper):
    for dep in imports(module):
        if dep.startswith("BeyondAlekhnovich."):
            print(" ", module, "->", dep)
print("Module imports only. A file may contain many declarations that the headline proof never uses.")
