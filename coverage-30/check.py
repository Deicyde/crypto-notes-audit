"""Audit the published proof register for the 30 remaining notes. No upstream code runs."""

import argparse
from collections import Counter
from functools import cache
import csv
from hashlib import sha1
from io import StringIO
import json
from pathlib import Path
import posixpath
import re
import subprocess
import sys
from urllib.parse import unquote

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from scan import strip  # Preserve line numbers while removing comments from Lean files.

PIN = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
BASE = "53792cd6a595ab5a0f2369bb7230074a5038c131"
URL = f"https://github.com/anthropics/crypto-notes/blob/{PIN}/"
if not __debug__:
    raise SystemExit("Run without -O.")
cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("source", type=Path)
cli.add_argument(
    "--write",
    action="store_true",
    help="Regenerate the printed indexes, lookup and summary. Never changes the manual guide tables.",
)
args = cli.parse_args()
source = args.source.resolve()


def git(folder, *args):
    return subprocess.check_output(
        ["git", "--no-replace-objects", "-C", folder, *args]
    ).decode()


def frozen(path):
    return git(HERE, "show", BASE + ":" + path)


def tsv(s):
    return list(csv.DictReader(StringIO(s), delimiter="\t"))


def emit(path, rows):
    stream = StringIO()
    csv.writer(stream, delimiter="\t", lineterminator="\n").writerows(rows)
    data = stream.getvalue().encode()
    if args.write:
        path.write_bytes(data)
    assert path.read_bytes() == data, path


notes = list(
    map(
        int,
        re.findall(
            r"^\| (\d+) \| Imports only \|", frozen("followup-130/README.md"), re.M
        ),
    )
)
assert notes == sorted(set(notes)) and len(notes) == 30
inventory = tsv(frozen("results/map-all.tsv"))
blobs = {
    f: left.split()[2]
    for left, f in (
        row.split("\t")
        for row in git(source, "ls-tree", "-r", PIN, "--", "notes").splitlines()
    )
}
roots = {
    int(f[6:12]): f.removesuffix("lean/project.json")
    for f in blobs
    if re.fullmatch(r"notes/\d{6}-[^/]+/lean/project.json", f)
}


@cache
def data(f):
    b = (source / f).read_bytes()
    assert sha1(b"blob %d\0" % len(b) + b).hexdigest() == blobs[f], f
    return b


@cache
def lines(f):
    return data(f).decode().splitlines()


# Only scan explicit singular references to a numbered item. This deliberately
# ignores section numbers, compressed lists, ranges and prose descriptions.
KINDS = "Theorem|Proposition|Lemma|Corollary|Definition|Assumption|Construction|Open Problem|Example|Remark|Fact|Claim|Observation|Convention|Question|Conjecture|Algorithm|Notation|Protocol|Problem|Game|Experiment|Hypothesis|Property|Model|Condition|Procedure"
REF = re.compile(r"\b(" + KINDS + r") +((?:[A-Z]|[0-9]+)\.[0-9]+)\b(?!\.\d)")
EXTERNAL = {
    (35, "Statements.lean", 156, "Theorem", "3.5"): "of Applebaum's survey",
    (83, "Statements.lean", 41, "Theorem", "3.1"): "of their paper",
}


def tex_items(folder):
    formats = {
        e: label
        for name in ["series.sty", "macros.tex"]
        for e, label in re.findall(
            r"\\newtheorem\{(\w+)\}(?:\[theorem\])?\{([^}]+)\}",
            data(folder + name).decode(),
        )
    }

    def expand(name, seen):
        f = name if name.endswith((".tex", ".sty")) else name + ".tex"
        assert f not in seen and "/" not in f
        for i, line in enumerate(lines(folder + f), 1):
            active = re.split(r"(?<!\\)%", line)[0]
            for cmd, key in re.findall(
                r"\\(input|include|begin)\{([-.A-Za-z0-9_/]+)\}", active
            ):
                if cmd != "begin":
                    yield from expand(key, seen + [f])
                elif key in formats:
                    yield formats[key], f + "#L" + str(i)

    return list(expand("main", []))


def numeric_order(number):
    a, b = number.split(".")
    return ((0, int(a)) if a.isdigit() else (1, a)), int(b)


def published(n, stmt_files):
    root = roots[n]
    (pdf,) = [
        f
        for f in blobs
        if f.startswith(root) and f.endswith(".pdf") and "/" not in f[len(root) :]
    ]
    # Both Poppler programs read the byte-verified file. The heading text is
    # checked on the physical page of the PDF destination. It is not copied.
    before = data(pdf)
    dests = subprocess.check_output(["pdfinfo", "-dests", source / pdf]).decode()
    items = re.findall(r'^\s*(\d+) [^\n"]*"theorem\.([^"]+)"', dests, re.M)
    anchors = {label: int(page) for page, label in items}
    src = tex_items(root + "tex/")
    assert len(items) == len(anchors) == len(src) > 0, (n, len(anchors), len(src))
    pages = (
        subprocess.check_output(["pdftotext", "-raw", source / pdf, "-"])
        .decode()
        .split("\f")
    )
    assert (source / pdf).read_bytes() == before
    order = sorted(anchors, key=numeric_order)
    index = dict(zip(order, src, strict=True))
    for label, (kind, site) in index.items():
        page = pages[anchors[label] - 1]
        assert re.search(
            r"(?m)^\s*"
            + re.escape(kind)
            + r"\s+"
            + re.escape(label)
            + r"\b(?:\.|\s*\()",
            page,
        ), (n, label, kind, site)
    mentions = {key: [[], []] for key in index}
    external = set()
    for f in [root + "lean/README.md", *sorted(stmt_files)]:
        for line, text in enumerate(lines(f), 1):
            for kind, label in REF.findall(text):
                identity = n, Path(f).name, line, kind, label
                if identity in EXTERNAL:
                    assert EXTERNAL[identity] in text
                    external.add(identity)
                    continue
                assert label in index and index[label][0] == kind, (
                    n,
                    f,
                    line,
                    kind,
                    label,
                )
                is_lean = f.endswith(".lean")
                where = (
                    f.removeprefix(root + "lean/") + "#L" + str(line)
                    if is_lean
                    else str(line)
                )
                mentions[label][int(is_lean)].append(where)
    assert external == {k for k in EXTERNAL if k[0] == n}
    table = [
        [
            "number",
            "item",
            "tex_site",
            "pdf_page",
            "guide_lines",
            "statement_file_sites",
        ]
    ]
    for label in order:
        table.append(
            [
                label,
                *index[label],
                anchors[label],
                *(",".join(v) or "-" for v in mentions[label]),
            ]
        )
    emit(HERE / f"{n:03}/printed.tsv", table)
    return [
        len(index),
        sum(len(v[0]) for v in mentions.values()),
        sum(len(v[1]) for v in mentions.values()),
        len(external),
    ]


@cache
def scopes(f):
    # Scoped source forms in these files. Dotted namespaces can close one
    # component at a time. This models the patterns in this pin only.
    parents, history, opens = [], [], []
    for line in strip(data(f)).decode().splitlines():
        history.append((".".join(a for a in parents if a), tuple(opens)))
        m = re.match(
            r"^\s*(?:(?:noncomputable|public|private|meta)\s+)*(section|namespace|end)\b *(\S*)",
            line,
        )
        if m:
            if m[1] == "namespace":
                parents.extend(m[2].split("."))
            elif m[1] == "section":
                parents.append("")
            elif parents:
                del parents[-len(m[2].split(".")) :]
                opens = [(t, s) for t, s in opens if t <= len(parents)]
        if re.match(r"^\s*open\s+", line) and "Statements" in line.split()[1:]:
            opens.append(
                (len(parents), ".".join(a for a in [*parents, "Statements"] if a))
            )
    return history


def locate(site):
    f, i = site.split("#L")
    return f, int(i)


def qualify(prefix, name):
    if name.startswith("_root_."):
        return name[7:]
    return ".".join(x for x in [prefix, name] if x)


def header(site):
    f, i = locate(site)
    start, sep, _ = lines(f)[i - 1].partition(":=")
    assert sep and start.strip() == start.rstrip(), site
    return start.rstrip() + " := _"


def refs(name, s):
    return re.search(r"(?<![\w'])" + re.escape(name) + r"(?![\w'])", s) is not None


def parse_headers(pairs):
    # Inert parser controls include an extra binder and a different type.
    probes = [
        "def Audit.Example : Prop := _",
        "theorem sample : Audit.Example := _",
        "theorem sample (h : True) : Audit.Example := _",
        "theorem sample : Audit.Other := _",
    ]
    tests = [header(row[col]) for row in pairs for col in ("Statement", "Declaration")]
    raw = subprocess.check_output(
        ["lean", "+leanprover/lean4:v4.34.1", "--run", HERE / "Headers.lean"],
        input="\n".join(probes + tests) + "\n",
        text=True,
    ).splitlines()
    assert raw[:4] == [
        "def\tAudit.Example\tProp",
        "theorem\tsample\tAudit.Example",
        "different signature",
        "theorem\tsample\tAudit.Other",
    ]
    assert len(raw) == len(tests) + 4
    result = {}
    for r, defn, thm in zip(pairs, raw[4::2], raw[5::2], strict=True):
        a, stmt, prop = defn.split("\t")
        b, theorem, target = thm.split("\t")
        assert (a, b, prop, target) == ("def", "theorem", "Prop", r["Type"]), r[
            "Statement"
        ]
        tf, ti = locate(r["Declaration"])
        sf, si = locate(r["Statement"])
        tp, opens = scopes(tf)[ti - 1]
        sp, _ = scopes(sf)[si - 1]
        assert qualify(tp, theorem) == r["Name"], r["Declaration"]
        # Unqualified identifiers may be resolved in an enclosing namespace.
        # Note 80 has an explicit _root_ proof inside a nested namespace.
        path = tp.split(".")
        candidates = [qualify(".".join(path[:i]), target) for i in range(len(path) + 1)]
        candidates.extend(qualify(ns, target) for _, ns in opens)
        full = qualify(sp, stmt)
        assert full in candidates, (r["Declaration"], r["Statement"])
        assert r["Declaration"] not in result
        result[r["Declaration"]] = full
    return result


all_pairs = [
    r for r in inventory if int(r["Note"]) in notes and r["Role"] == "theorems"
]
assert len(all_pairs) == len({r["Statement"] for r in all_pairs}) == 474
parsed = parse_headers(all_pairs)
print(
    "Parsed",
    len(parsed),
    "theorem and proposition header pairs. Four parser controls matched.",
    flush=True,
)


def guide(n):
    root = roots[n] + "lean/"
    readme = lines(root + "README.md")
    assert re.findall(
        r"\bcheck\.py\s+([^\s`]+)", data(root + "README.md").decode()
    ) == [roots[n].split("/")[1][7:]], n
    registry = lines(root + "project.json")
    groups = json.loads(data(root + "project.json"))["checks"]
    actual = [r for r in inventory if int(r["Note"]) == n]
    assert set(groups) == {row["Group"] for row in actual}
    for g, group in groups.items():
        for role in ("theorems", "steps"):
            assert [
                row["Name"]
                for row in actual
                if row["Group"] == g and row["Role"] == role
            ] == group.get(role, []), (n, g, role)
    rows = [r for r in actual if r["Role"] == "theorems"]
    records = tsv((HERE / f"{n:03}/guide.tsv").read_text())
    direct = 0
    assert len(rows) == len(records) and len({x["proof_site"] for x in records}) == len(
        rows
    )
    suffixes = Counter(x["Type"].split(".")[-1] for x in rows)
    proofs = Counter(x["Name"].split(".")[-1] for x in rows)
    assert max(proofs.values()) == 1
    short_only = 0
    for r in rows:
        (record,) = [x for x in records if x["proof_site"] == r["Declaration"]]
        assert record["statement_site"] == r["Statement"]
        ln = int(record["registry_line"])
        assert (
            1 <= ln <= len(registry)
            and json.loads(registry[ln - 1].strip().rstrip(",")) == r["Name"]
        )
        formal = parsed[r["Declaration"]]
        assert formal == r["Type"] or formal.endswith("." + r["Type"]), r["Statement"]
        last = r["Type"].split(".")[-1]
        names = {r["Name"].split(".")[-1], r["Type"]}
        if suffixes[last] == 1:
            names.add(last)
        found = {
            i for i, line in enumerate(readme, 1) if any(refs(k, line) for k in names)
        }
        direct += bool(found)
        if not found and any(refs(last, line) for line in readme):
            short_only += 1
        assert (
            int(record["guide_line"]) in found if record["guide_line"] else not found
        ), (n, ln, found)
    assert len({parsed[r["Declaration"]] for r in rows}) == len(rows)
    stmt_files = {locate(r["Statement"])[0] for r in rows}
    return [
        len(groups),
        len(rows),
        len(actual) - len(rows),
        direct,
        len(rows) - direct,
        short_only,
        *published(n, stmt_files),
    ]


columns = "note groups named steps direct no_direct ambiguous_tail printed guide_refs statement_refs external_refs".split()
table = [columns]
for n in notes:
    table.append([n, *guide(n)])
emit(HERE / "summary.tsv", table)
totals = {col: sum(r[i] for r in table[1:]) for i, col in enumerate(columns) if i}
print("Projects:", len(notes))
for col, count in totals.items():
    print(f"{col}: {count}")
print("No direct reference:", ", ".join(f"{r[0]} ({r[5]})" for r in table[1:] if r[5]))
assert totals["named"] == 474 and totals["steps"] == 1091
assert totals["printed"] == 695
assert totals["external_refs"] == len(EXTERNAL)


def lookup():
    doc = [
        "# The 40 registrations without a direct guide match",
        "",
        "The [review](README.md) explains the name search. Each note links to the evidence for its classification. Each registration links to the exact entry in the pinned project file.",
        "",
        "| Note | Guide coverage | Registered proof | Statement | Proof |",
        "| ---: | --- | --- | --- | --- |",
    ]
    counts = Counter()

    def link(site):
        f, i = locate(site)
        return f"[{Path(f).name} L{i}]({URL}{site})"

    for n in notes:
        manifest = roots[n] + "lean/project.json"
        for row in tsv((HERE / f"{n:03}/guide.tsv").read_text()):
            if row["guide_line"]:
                continue
            ln = int(row["registry_line"])
            name = json.loads(lines(manifest)[ln - 1].strip().rstrip(",")).split(".")[
                -1
            ]
            # Manual interpretations documented in the five individual reviews.
            assert n in (35, 62, 63, 95, 101)
            if n == 35 and ln == 49:
                assert name == "sparse_lpn_uniform_with_repetitions"
                category = "Outside naming rule"
            elif n in (95, 101) or (
                n == 63 and "/ModelTests.lean#" in row["statement_site"]
            ):
                category = "Grouped tests"
            else:
                category = "Naming rule"
            counts[category] += 1
            doc.append(
                f"| [{n}]({n:03}/Review.md) | {category} | [`{name}`]({URL}{manifest}#L{ln}) | {link(row['statement_site'])} | {link(row['proof_site'])} |"
            )
    assert counts == {"Naming rule": 30, "Grouped tests": 9, "Outside naming rule": 1}
    assert sum(counts.values()) == totals["no_direct"]
    for category, count in counts.items():
        print(f"{category}: {count}")
    out = HERE / "Lookup.md"
    buf = ("\n".join(doc) + "\n").encode()
    if args.write:
        out.write_bytes(buf)
    assert out.read_bytes() == buf


lookup()


def upstream_links():
    paths = set(git(source, "ls-tree", "-r", "-t", "--name-only", PIN).splitlines())
    count = 0
    for n in notes:
        for sub in ("README.md", "lean/README.md"):
            doc = roots[n] + sub
            for href in re.findall(r"\]\(([^)\s]+)\)", data(doc).decode()):
                path, _, anchor = unquote(href).partition("#")
                if path.startswith(("https://", "http://")):
                    continue
                target = (
                    posixpath.normpath(posixpath.join(posixpath.dirname(doc), path))
                    if path
                    else doc
                )
                assert not anchor and target in paths, (doc, href)
                count += 1
    print("Guide commands matched to project directories:", len(notes))
    print("Local inline links in upstream READMEs checked:", count)


upstream_links()


def links():
    referenced = set()
    local = 0
    docs = sorted(HERE.glob("???/Review.md"))
    assert [int(p.parent.name) for p in docs] == notes
    for doc in docs:
        body = doc.read_text()
        aliases = dict(re.findall(r"(?m)^\[([^\]]+)\]:\s*(\S+)", body))
        for label in re.findall(r"\[[^\]\n]+\]\[([^\]\n]+)\]", body):
            assert label in aliases, (doc, label)
        for link in list(aliases.values()) + re.findall(r"\]\(([^)\s]+)\)", body):
            path, _, anchor = unquote(link).partition("#")
            if path.startswith(URL):
                f = path[len(URL) :]
                data(f)
                referenced.add(f)
                if anchor:
                    m = re.fullmatch(r"L(\d+)(?:-L(\d+))?", anchor)
                    assert m and 1 <= int(m[1]) <= int(m[2] or m[1]) <= len(lines(f)), (
                        doc,
                        link,
                    )
            else:
                assert not path.startswith("http") and (doc.parent / path).is_file(), (
                    doc,
                    path,
                )
                local += 1
    print("Distinct pinned files cited in the 30 reports:", len(referenced))
    print("Local report links checked:", local)


links()
