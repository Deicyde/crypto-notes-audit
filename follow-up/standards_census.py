"""Audit the published theorem count at a9d52cd. Use Python 3.11 or newer.
Usage: python3 standards_census.py CHECKOUT RESULTS [LEAN_DECLARATIONS_TSV]
Reads source as data. A source-based name match is provisional.
"""

from pathlib import Path
from collections import Counter, defaultdict
import csv, re, sys

TOKEN = re.compile(
    rb"""--[^\n]*|/-|(?<![a-zA-Z0-9_'])'(?:\\.|[^\\'\n])'|(?<![a-zA-Z0-9_'])r(\#*)".*?"\1|"(?:[^"\\]++|\\.)*+" """.rstrip(),
    re.S,
)
NEST = re.compile(rb"/-|-/")
cmd = re.compile(
    r"(?m)^(?:(?:private |protected |public |noncomputable |meta |unsafe |local |scoped |nonrec |@\[.*?\]\s+)*)(namespace|section|mutual|end|instance|theorem|lemma|def|abbrev|opaque|class|structure|inductive|alias)\b[ \t]*([^\s:({\[]*)"
)


def lexical(s):
    # Preserve line numbers when removing nested comments.
    b = s.encode()
    i = 0
    parts = []
    while m := TOKEN.search(b, i):
        parts.append(b[i : m.start()])
        i = m.end()
        if m[0] == b"/-":
            z = 1
            while z and (t := NEST.search(b, i)):
                z += 1 if t[0] == b"/-" else -1
                i = t.end()
        parts.append(
            (b" " + b"\n" * b.count(b"\n", m.start(), i))
            if m[0][:2] in [b"/-", b"--"]
            else m[0]
        )
    parts.append(b[i:])
    return b"".join(parts).decode()


def readsrc(p):
    s = lexical(p.read_text())
    stack = []
    last = 0
    line = 1
    for t in cmd.finditer(s):
        typ, name = t.groups()
        line += s.count("\n", last, t.start())
        last = t.start()
        if typ in ("namespace", "section", "mutual"):
            stack.extend((part, typ) for part in name.split("."))
            continue
        if typ == "end":
            if not stack:
                continue
            a = stack.pop()
            if name and name != a[0] and name.endswith("." + a[0]):
                suffix = a[0]
                while stack and suffix != name and name.endswith("." + suffix):
                    suffix = stack.pop()[0] + "." + suffix
            continue
        ns = ".".join(a for a, b in stack if b == "namespace")
        full = (
            (ns + "." if ns else "") + name
            if not name.startswith("_root_.")
            else name[7:]
        )

        yield full, typ, line


docdir = Path(sys.argv[1]).resolve() / "notes/000014-standards"
out = Path(sys.argv[2])
out.mkdir(exist_ok=True, parents=True)
decls = {}
if len(sys.argv) > 3:
    for name, kind, module in csv.reader(Path(sys.argv[3]).open(), delimiter="\t"):
        decls[name] = (kind, module)
locked = defaultdict(list)
for lock in sorted(docdir.rglob("claims.lock")):
    for index, line in enumerate(lock.read_text().splitlines(), 1):
        if line.strip() and not line.startswith("#"):
            digest, name = line.split()
            locked[name].append(f"{lock.relative_to(docdir)}#L{index}")
std = docdir / "lean/Standards"
kinds = defaultdict(list)
for folder in [std, docdir / "theorems/Theorems"]:
    for p in sorted(folder.rglob("*.lean")):
        for a, k, l in readsrc(p):
            kinds[a].append((k, str(p.relative_to(docdir)), l))
hits = Counter()
rows = []
for p in sorted(std.glob("*/clauses.tsv")):
    doc = p.parent.name
    files = sum(
        (
            [*d.glob(doc + ".lean"), *(d / doc).rglob("*.lean")]
            for d in [std, docdir / "theorems/Theorems"]
        ),
        [],
    )
    # Replicate table.py's suffix test on the raw source of this document.
    last = {
        n.split(".")[-1]
        for n in re.findall(r"\btheorem (\S+)", "".join(f.read_text() for f in files))
    }
    clause_lines = defaultdict(list)
    with p.open() as table:
        reader = csv.DictReader(table, delimiter="\t")
        for row in reader:
            if row["kind"] == "proved":
                for item in row["leanNames"].split():
                    clause_lines[item].append(
                        f"{p.relative_to(docdir)}#L{reader.line_num}"
                    )
    for n in sorted(clause_lines):
        # Resolve a local declaration first, then a shared or qualified name.
        fq = "Standards." + doc + "." + n
        if not kinds.get(fq) and kinds.get("Standards." + n):
            fq = "Standards." + n
        cand = kinds.get(fq, [])
        key = cand[0][0] if len(cand) == 1 else "multiple" if cand else "missing"
        key = ("in-" if n.split(".")[-1] in last else "out-") + key
        hits[key] += 1

        site = " ".join(f"{file}#L{line}" for _, file, line in cand)
        rows.append(
            (
                doc,
                n,
                key,
                site,
                fq,
                *decls.get(fq, ("", "")),
                " ".join(locked.get(fq, [])),
                " ".join(clause_lines[n]),
            )
        )
print("Distinct (document, name) pairs in proved rows:", len(rows))
print(
    "Count using upstream rule:", sum(v for k, v in hits.items() if k.startswith("in-"))
)
for k, v in sorted(hits.items()):
    print(k, v)
cited = [r for r in rows if r[2].endswith("-theorem")]
included = [r for r in cited if r[2] == "in-theorem"]
omitted = [r for r in cited if r[2] == "out-theorem"]
for title, group in [
    ("All explicit theorem matches", cited),
    ("Counted", included),
    ("Omitted", omitted),
]:
    print(
        title, len(group), "references,", len(set(r[3] for r in group)), "source sites"
    )
print("Omitted by document:", sorted(Counter(r[0] for r in omitted).items()))
print(
    "Omitted sites also counted in another row:",
    len({r[3] for r in included} & {r[3] for r in omitted}),
)
print(
    "Sites counted multiple times:",
    [(k, v) for k, v in sorted(Counter(r[3] for r in included).items()) if v > 1],
)
print("Unresolved:", [r[:2] for r in rows if r[2].endswith(("missing", "multiple"))])
if decls:
    print(
        "Omitted matches confirmed as Lean theorems:",
        sum(r[5] == "theorem" for r in omitted),
        "references,",
        len({r[3] for r in omitted if r[5] == "theorem"}),
        "source sites",
    )
    print(
        "Remaining omitted references with exact lock names:",
        sum(r[5] != "theorem" and bool(r[7]) for r in omitted),
        "references,",
        len({r[3] for r in omitted if r[5] != "theorem" and r[7]}),
        "source sites",
    )
    print(
        "Omitted without either corroboration:",
        [r[4] for r in omitted if r[5] != "theorem" and not r[7]],
    )
    print(
        "Source theorem matches classified other in Lean:",
        [r[4] for r in cited if r[5] == "other"],
    )
    print(
        "Counted instances confirmed as Lean theorems:",
        sum(r[2] == "in-instance" and r[5] == "theorem" for r in rows),
    )
for name, data in [("resolved", rows), ("omitted", omitted)]:
    with (out / (name + ".tsv")).open("w", newline="") as f:
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow(
            [
                "Document",
                "Name",
                "Count and source kind",
                "Source",
                "Candidate full name",
                "Lean kind in subset",
                "Lean module in subset",
                "Exact full name in claims.lock",
                "Proved rows citing this name",
            ]
        )
        writer.writerows(data)
