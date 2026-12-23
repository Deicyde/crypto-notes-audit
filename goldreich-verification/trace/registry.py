"""Map Note 18's 22 named theorem headers to source definitions, without elaboration."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import re

with redirect_stdout(StringIO()):
    import imports as graph

prefix = "https://github.com/anthropics/crypto-notes/blob/" + graph.PIN + "/"
paper = graph.project(graph.NOTE)[0]
types = {}
proofs = {}
expected = {t for group in graph.groups.values() for t in group["theorems"]}


def headers(module):
    file = paper.joinpath(*module.split(".")).with_suffix(".lean")
    stack = []
    for n, line in enumerate(file.read_text().splitlines(), 1):
        if match := re.fullmatch(r"namespace ([\w.]+)", line):
            stack.append(match[1])
        elif match := re.fullmatch(r"end ([\w.]+)", line):
            # Only the files with selected headers are used below.
            if stack and match[1] == stack[-1]:
                stack.pop()
        elif stack:
            yield ".".join(stack), line, prefix + file.relative_to(graph.root).as_posix() + "#L" + str(n)


for module in sorted(graph.all_paper):
    for ns, line, link in headers(module):
        match = re.match(r"^theorem (\w+) : (\w+) (?:\:=|where\b)", line)
        if match and ns + "." + match[1] in expected:
            name = ns + "." + match[1]
            assert name not in proofs, name
            proofs[name] = (module, ns + "." + match[2], link)

assert set(proofs) == expected and len(expected) == 22, expected - set(proofs)
for label, group in graph.groups.items():
    modules = graph.closure(group["modules"])
    for module in group["statements"]:
        for ns, line, link in headers(module):
            if match := re.match(r"^def (\w+) : Prop :=", line):
                name = ns + "." + match[1]
                assert name not in types, name
                types[name] = (module, link)
    for name in group["theorems"]:
        module, prop, _ = proofs[name]
        assert module in modules
        assert types[prop][0] in group["statements"], prop
assert len({prop for _, prop, _ in proofs.values()}) == 22

print("# Note 18 · The 22 named theorem headers\n")
print("Each link opens the corresponding declaration at the pinned revision. "
      "The rows follow the project registry. This is a source map. It does not check "
      "proof bodies, elaborated types, or coverage of every supporting proposition.\n")
print("| Group | Theorem | Statement |")
print("|---|---|---|")
for label, group in graph.groups.items():
    for name in group["theorems"]:
        module, prop, link = proofs[name]
        print(f"| {label} | [`{name}`]({link}) | [`{prop}`]({types[prop][1]}) |")
