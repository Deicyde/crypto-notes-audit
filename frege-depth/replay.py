"""Check the Lean certificate in the pinned project's environment. See Frege.md."""
from pathlib import Path
import argparse
import os
import subprocess
import sys
import tempfile

PIN = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
HERE = Path(__file__).resolve().parent
PREFIX = "notes/000173-frege-depth-hierarchy/lean/"


def sources(root):
    """Read the propositional theorem's dependency closure from the pinned Git tree."""
    imports = set()
    modules = {}

    def visit(name):
        if not name.startswith("DepthHierarchy."):
            imports.add(name)
            return
        if name in modules:
            return
        obj = PIN + ":" + PREFIX + name.replace(".", "/") + ".lean"
        text = subprocess.check_output(["git", "-C", root, "show", obj], text=True)
        body = []
        for line in text.splitlines():
            if line.startswith("import "):
                visit(line.split()[1])
            else:
                body.append(line)
        modules[name] = "\n".join(body)

    visit("DepthHierarchy.Main")
    if len(modules) != 38:
        raise RuntimeError("Unexpected upstream module count")
    return sorted(imports), modules


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("checkout", type=Path, help="root of the pinned upstream checkout")
    group = ap.add_mutually_exclusive_group()
    group.add_argument("--direct", action="store_true", help="use the standard DepthHierarchy.Main build")
    group.add_argument("--imports", action="store_true", help="list the shared modules required for bundled replay")
    args = ap.parse_args()
    root = args.checkout.resolve()
    head = subprocess.check_output(["git", "-C", root, "rev-parse", "HEAD"], text=True).strip()
    if head != PIN:
        raise SystemExit("Use upstream commit " + PIN)
    if args.imports:
        imports, _ = sources(root)
        print(*[i for i in imports if i.startswith("Shared.")], "Shared.ProofSystems.Resolution.Basic")
        return
    if not os.environ.get("LEAN_PATH"):
        raise SystemExit("Please use lake env or supply LEAN_PATH for the pinned dependencies.")
    lean = ["lean", "-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
            "-Dlinter.all=false", "-DwarningAsError=true"]
    with tempfile.TemporaryDirectory(prefix="frege173-") as scratch:
        folder = Path(scratch)
        env = dict(os.environ)
        env["LEAN_PATH"] = scratch + os.pathsep + env["LEAN_PATH"]

        def compile_module(name, text):
            src = folder / (name + ".lean")
            src.write_text(text)
            subprocess.run([*lean, "-R", folder, "-o", folder / (name + ".olean"), src],
                           check=True, env=env)

        source = (HERE / "Certificate.lean").read_text()
        if not args.direct:
            imports, modules = sources(root)
            # Leave every upstream declaration intact. Hoist imports and keep each
            # module body inside a separate section to scope open/local commands.
            prelude = "\n".join("import " + mod for mod in imports)
            body = "".join("\n-- " + mod + "\nsection\n" + text + "\nend\n"
                           for mod, text in modules.items())
            compile_module("Full173", prelude + "\n" + body)
            source = source.replace("import DepthHierarchy.Main\n", "import Full173\n", 1)
        compile_module("Certificate", source)


if __name__ == "__main__":
    main()
