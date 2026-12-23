"""Run only the pinned source filters for Note 18, without loading the project or starting Lean."""
import ast
from collections import Counter
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
import re
from types import FunctionType, SimpleNamespace

# imports.py computes the graph from the pinned checkout passed on the command line.
with redirect_stdout(StringIO()):
    import imports as graph

if not __debug__:
    raise RuntimeError("Run without Python optimization.")


def reject(detail):
    raise ValueError(detail)


# Both modules have executable top-level code. Never import either one.
# Validate exact file bytes, take only literal regex arguments, then compile
# individual pure function definitions. No upstream top-level code is run.
env = {"__builtins__": {"int": int, "list": list, "zip": zip, "any": any},
       "read": lambda text: text, "re": re, "sys": SimpleNamespace(exit=reject)}


def extract(filename, digest, patterns, helpers):
    raw = (graph.base / filename).read_bytes()
    if sha256(raw).hexdigest() != digest:
        reject("Unexpected checker version " + filename)
    nodes = ast.parse(raw).body
    for node in nodes:
        if isinstance(node, ast.Assign) and len(node.targets) == 1:
            key = node.targets[0]
            if not isinstance(key, ast.Name) or key.id not in patterns:
                continue
            call = node.value
            assert ast.unparse(call.func) == "re.compile" and not call.keywords
            assert len(call.args) in {1, 2}
            flags = {"re.S": re.S, "re.M": re.M}[ast.unparse(call.args[1])] if len(call.args) == 2 else 0
            env[key.id] = re.compile(ast.literal_eval(call.args[0]), flags)
        elif isinstance(node, ast.FunctionDef) and node.name in helpers:
            assert not node.decorator_list and not node.args.defaults
            part = compile(ast.Module(body=[node], type_ignores=[]), filename, "exec")
            body, = [obj for obj in part.co_consts if getattr(obj, "co_name", None) == node.name]
            env[node.name] = FunctionType(body, env)
    assert (patterns | helpers) <= env.keys()
    print(filename, digest)


print("Revision", graph.PIN)
extract("build.py", "ae70e35f9f2594340e3d67082bec4d0194b53b1caede837eff8fe80541646c6a",
        {"TOKEN", "NESTING", "HEADER"}, {"pieces", "without_comments", "imports"})
extract("check.py", "5af57ac71ba2fd331868041f532c352fdb72a8c3239615927534ffac6d9b81c0",
        {"FORBIDDEN", "TOKENS", "RUNS", "REACHES", "PROGRAMS", "NOTATION"}, {"code", "under"})
statements = graph.closure(m for group in graph.groups.values() for m in group["statements"])
programs = []
tactics = []
notation = []
counts = Counter()
for module in sorted(graph.full):
    directory, _, config = graph.project(graph.owners[module.partition(".")[0]])
    text = directory.joinpath(*module.split(".")).with_suffix(".lean").read_text(encoding="utf-8")
    # The only read requested by the extracted code helper is served from memory.
    code = env["code"](SimpleNamespace(file=text))
    stripped = env["without_comments"](text)
    expected = {m for m in graph.imports(module) if m.partition(".")[0] not in {"Init", "Std", "Lean"}}
    assert set(env["imports"](stripped)) == expected, ("header", module)
    # check.py lines 112-119. The second program check runs only on RUNS hits.
    assert not env["FORBIDDEN"].search(code) and not env["TOKENS"].search(stripped), ("source", module)
    if env["RUNS"].search(code):
        assert module in config.get("programs", []), ("unregistered program", module)
        assert not env["REACHES"].search(stripped), ("program source", module)
        programs.append(module)
    if module not in statements:
        continue
    # check.py lines 75-88. Resolve the longest flag prefix as in build.py:144-145.
    is_library = config.get("library", False)
    assert is_library or env["under"](module, config.get("trusted", [])), ("prefix", module)
    counts["library" if is_library else "listed"] += 1
    table = {"": ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false"], **config.get("flags", {})}
    prefix = max((p for p in table if not p or (module + ".").startswith(p + ".")), key=len)
    assert [x for x in table[prefix] if x.startswith("-DautoImplicit=")] == ["-DautoImplicit=false"], module
    if env["PROGRAMS"].search(code):
        assert is_library and module in config.get("tactics", []), ("unregistered tactic", module)
        tactics.append(module)
    for token in env["NOTATION"].findall(stripped):
        entry = "notation %s %s" % (module, token.strip())
        assert entry in config.get("read", []), ("notation", module)
        notation.append(entry)

print("Project modules passing source filters and import cross-check:", len(graph.full))
print("RUNS matches, all listed under programs and passing REACHES:", len(programs))
for name in programs:
    print(" ", name)
print("Statement modules passing prefix, flag, tactic and notation checks:", len(statements))
print("Library modules:", counts["library"], "| Modules under trusted prefixes:", counts["listed"])
print("Statement modules matching PROGRAMS, all permitted tactics:", len(tactics))
for name in tactics:
    print(" ", name)
print("Statement notation matches, all listed under read:", len(notation))
for entry in notation:
    print(" ", entry)
print("Source-only checks. No Lean compilation, kernel replay, axiom audit or negative controls.")
