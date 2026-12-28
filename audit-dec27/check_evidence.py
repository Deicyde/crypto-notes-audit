"""Verify a published audit-dec27 checkout. Python 3.10+, Git, no network access."""
import hashlib
from pathlib import Path
import re
from subprocess import check_output
import sys
from urllib.parse import unquote, urldefrag

PIN = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
BLOB = "https://github.com/anthropics/crypto-notes/blob/"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$", re.M)


def require(condition, problem):
    if not condition:
        raise ValueError(problem)


def git(root, *args):
    return check_output(["git", "-C", str(root), *args]).decode()


def check(root, source):
    audit = root / "audit-dec27"
    require(git(source, "rev-parse", "HEAD").strip() == PIN, "wrong source revision")
    require(not git(source, "status", "--porcelain", "--untracked-files=no"), "modified source")
    source_files = set(git(source, "ls-files", "-z").split("\0"))
    tracked = set(git(root, "ls-files", "-z", "--", "audit-dec27").split("\0")) - {""}
    manifest = {}
    for line in (root / "SHA256SUMS.txt").read_text().splitlines():
        digest, name = line.split("  ", 1)
        if name.startswith("audit-dec27/"):
            require(name not in manifest, ("duplicate file", name))
            manifest[name] = digest
    require(tracked and tracked == set(manifest), ("manifest mismatch", tracked ^ set(manifest)))
    index = (audit / "README.md").read_text()
    rows = re.findall(r"^\| Note (\d{3})\b", index, re.M)
    require(rows and len(rows) == index.count("\n| Note "), "review table format")
    folders = {n.split("/")[1] for n in tracked if n.count("/") > 1}
    reports = set()
    seen = set()
    counts = {"local links": 0, "source links": 0, "line ranges": 0}
    lengths = {}
    for name in sorted(tracked):
        path = root / name
        require(hashlib.sha256(path.read_bytes()).hexdigest() == manifest[name], ("checksum", name))
        if path.suffix == ".log":
            text = path.read_text()
            require("sorryAx" not in text and "uses `sorry`" not in text, ("placeholder", name))
            matches = list(REPORT.finditer(text))
            require(len(matches) == text.count("depends on axioms:") +
                    text.count("does not depend on any axioms"), ("unparsed axiom report", name))
            for match in matches:
                axioms = {x.strip() for x in (match[2] or "").split(",")} - {""}
                require(axioms <= ALLOWED, ("unexpected axiom", name, match[1], axioms))
                reports.add((path.parent, match[1]))
                if path.parent != audit:
                    seen.add(name.split("/")[1])
        if path.suffix != ".md":
            continue
        text = path.read_text()
        links = re.findall(r"\]\(([^)\s]+)", text)
        links += re.findall(r"^\[[^\]\n]+\]:[ \t]+(\S+)", text, re.M)
        for link in links:
            url, anchor = urldefrag(link)
            if url.startswith(BLOB):
                require(url.startswith(BLOB + PIN + "/"), ("unfixed revision", name, link))
                target = (source / unquote(url[len(BLOB + PIN + "/"):])).resolve()
                require(target.is_relative_to(source) and target.is_file(), (name, link))
                require(target.relative_to(source).as_posix() in source_files, ("untracked source", link))
                counts["source links"] += 1
            elif url and not re.match(r"^[a-zA-Z]+:", url):
                target = (path.parent / unquote(url)).resolve()
                require(target.is_relative_to(root) and target.exists(), (name, link))
                if target.is_relative_to(audit) and target.is_file():
                    require(target.relative_to(root).as_posix() in tracked, (name, link))
                counts["local links"] += 1
            else:
                continue
            lines = re.fullmatch(r"L(\d+)(?:-L?(\d+))?", anchor)
            if lines:
                if target not in lengths:
                    lengths[target] = len(target.read_bytes().splitlines())
                start, end = int(lines[1]), int(lines[2] or lines[1])
                require(1 <= start <= end <= lengths[target], (name, link, lengths[target]))
                counts["line ranges"] += 1

    for folder in folders:
        require("(" + folder + "/" in index, ("unindexed directory", folder))
        require(folder in seen, ("missing axiom reports", folder))
    print("Pinned source", PIN)
    print("Review rows", len(rows))
    print("Distinct primary note numbers", len(set(rows)))
    print("Indexed directories with Lean reports", len(folders))
    print("Lean source files excluding templates", sum(n.endswith(".lean") for n in tracked))
    print("Distinct (log directory, reported declaration name) pairs", len(reports))
    print("Recorded axiom lists only use propext, Classical.choice and Quot.sound")
    for key, value in counts.items():
        print("Checked", key, value)
    print("Tracked files matched to SHA256SUMS.txt", len(tracked))


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: python3 check_evidence.py /path/to/pinned/crypto-notes")
    check(Path(__file__).resolve().parents[1], Path(sys.argv[1]).resolve())
