"""List the local source imports of the alternative route at the audit pin."""
import re
import subprocess
import sys
from pathlib import Path

source = Path(sys.argv[1]).resolve()
note = source / "notes/000213-additive-basis-conjecture-proof/lean"
pin = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
assert subprocess.check_output(["git", "-C", source, "rev-parse", "HEAD"], text=True).strip() == pin
seen = set()


def visit(name):
    if name in seen or name == "Mathlib":
        return
    assert name.startswith("AdditiveBases.")
    path = note.joinpath(*name.split(".")).with_suffix(".lean")
    original = subprocess.check_output(["git", "-C", source, "show", pin + ":" +
                                        path.relative_to(source).as_posix()])
    assert path.read_bytes() == original
    seen.add(name)
    for dep in re.findall(r"^import (\S+)[ \t]*$", original.decode(), re.MULTILINE):
        visit(dep)


visit("AdditiveBases.LinearForms")
assert len(seen) == 9 and "AdditiveBases.Levels" in seen
assert all(not name.startswith("AdditiveBases.Conjecture") for name in seen)
print(*sorted(seen), sep="\n")
print("The source import closure includes Levels and excludes Conjecture and its submodules.")
