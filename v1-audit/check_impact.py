"""Check one review snapshot against Git objects and the paper registry.

Run from a full checkout with the source checkout as the only argument.
This compares inventories, paths and counts. It does not check proof bodies.
"""
from collections import Counter
import csv
from io import StringIO
from functools import cache
import json
from pathlib import Path
import re
from subprocess import check_output
import sys
from urllib.parse import unquote

INDEX = "160f3a5580a7c510f0633ae5579a1aa8e4a003af"
SOURCE = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
root = Path(__file__).resolve().parents[1]
source = Path(sys.argv[1]).resolve()

def git(repo, *args):
    return check_output(["git","--no-replace-objects","-C",str(repo),*args]).decode()

@cache
def frozen(path):
    return git(root, "show", INDEX+":"+path)

def require(condition, detail):
    if not condition:
        raise ValueError(detail)

findings = re.findall(r"^\| (\d+) \| \[([^]]+)\]\(([^)]+)\)", frozen("FINDINGS.md"), re.M)
impact = Path(__file__).with_name("IMPACT.md").read_text()
rows = re.findall(r"^\| \[(\d+)\]\(([^)]+)\) \| ([^|]+) \| (\w+) \| ([^|\n]+) \|$", impact, re.M)
require([int(i) for i,topic,url in findings] == list(range(1,112)), "index order")
require(len(rows)==len(findings), "impact row count")
files = set(git(root,"ls-tree","-r","--name-only",INDEX).splitlines())
anchors=0
for (i,topic,url),(j,target,title,label,reason) in zip(findings,rows):
    link = target[3:] if target.startswith("../") else "v1-audit/"+target
    require((i,topic,url)==(j,title,link) and reason.strip(), (i,j,link,url))
    path,_,fragment = unquote(url).partition("#")
    require(path in files, url)
    if fragment:
        # The indexed fragments here all use simple ATX headings.
        headings = re.findall(r"^#+ (.*)$",frozen(path),re.M)
        ids = [re.sub(r"[^\w -]","",h.strip().lower()).replace(" ","-") for h in headings]
        require(fragment in ids, url)
        anchors+=1
counts = Counter(r[3] for r in rows)
require(counts==dict(Qualification=26, Local=26, Scope=40, Reporting=18, Open=1),counts)
for key,num in counts.items():
    require(f"| {key} | {num} |" in impact, key)
print("Matched 111 consecutive IDs, topic labels and evidence URLs including fragments.")
print("Evidence files exist at the snapshot. Matched",anchors,"fragments to source headings.")
print("Impact counts:", ", ".join(f"{k} {counts[k]}" for k in sorted(counts)))

notes = re.findall(r"^\| \[(\d+) ·",frozen("v1-audit/README.md"),re.M)
require(len(notes)==len(set(notes))==74, "note count")
seen = {n.zfill(6) for n in notes}
for n in notes:
    require(any(p.startswith(f"v1-audit/{n}/") for p in files),n)
paths = git(source,"ls-tree","-r","--name-only",SOURCE,"--","notes").splitlines()
projects = {p.split("/")[1][:6]:p for p in paths if re.fullmatch(r"notes/\d{6}-[^/]+/lean/project.json",p)}
require(len(projects)==204 and seen <= set(projects), "project inventory")
expected = Counter()
for n in sorted(seen):
    doc = json.loads(git(source,"show",SOURCE+":"+projects[n]))
    for group,details in doc["checks"].items():
        for role in ("theorems","steps"):
            for name in details.get(role,[]):
                expected[n,group,role,name] += 1
mapped = Counter((r["Note"],r["Group"],r["Role"],r["Name"])
                 for r in csv.DictReader(StringIO(frozen("results/map-all.tsv")),delimiter="\t")
                 if r["Note"] in seen)
require(expected==mapped and all(c==1 for c in expected.values()), "paper registry mismatch")
roles = Counter(k[2] for k in expected)
require(roles==dict(theorems=1086,steps=2712),roles)
print("Projects with a focused log row:",len(seen),"of",len(projects))
print("Other registered projects:",len(set(projects)-seen))
print("Of notes 139 through 220, no dedicated log row for",
      ", ".join(str(i) for i in range(139,221) if str(i).zfill(6) not in seen))
print("Registered entries in the 74 projects:",roles["theorems"],"theorems and",roles["steps"],"steps")
