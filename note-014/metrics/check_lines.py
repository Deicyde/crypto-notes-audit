"""Compile the counted files in a temporary directory and ask Lean for theorem ranges."""
import concurrent.futures
import graphlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

if not __debug__:
    raise SystemExit('Enable Python assertions.')
pin = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'
root = Path(sys.argv[1]).resolve()
assert subprocess.check_output(['git', '-C', root, 'rev-parse', 'HEAD'], text=True).strip() == pin
subprocess.run(['git', '-C', root, 'diff', '--quiet', pin, '--', 'notes/000014-standards/lean'], check=True)
src = root / 'notes/000014-standards/lean'
audit = Path(__file__).resolve().parent
toolchain = (src / 'lean-toolchain').read_text().strip()
lean = subprocess.check_output(['elan', 'which', 'lean'], cwd=src, text=True).strip()
assert 'version 4.34.1' in subprocess.check_output([lean, '--version'], text=True)
targets = set(re.findall(r'^import (Standards\..*)$', (audit / 'Ranges.lean').read_text(), re.M))
counted = list((src / 'Standards').glob('*[0-9]*.lean')) + list((src / 'Standards').glob('*[0-9]*/Requirements.lean'))
assert targets == {'.'.join(p.relative_to(src).with_suffix('').parts) for p in counted}
assert len(targets) == 116
def file(md):
    return src / (md.replace('.', '/') + '.lean')

deps = {}
pending = targets.copy()
while pending:
    md = pending.pop()
    deps[md] = set(re.findall(r'^(?:public )?import\s+([\w.]+)', file(md).read_text(), re.M))
    pending.update(deps[md] - deps.keys())

with tempfile.TemporaryDirectory() as tmp:
    env = dict(os.environ, LEAN_NUM_THREADS='1', LEAN_PATH=tmp)
    def build(md):
        out = Path(tmp) / (md.replace('.', '/') + '.olean')
        out.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run([lean, '-j1', '-DautoImplicit=false', '-o', out, file(md)],
                       env=env, cwd=src, stdout=sys.stderr, check=True)
    topo = graphlib.TopologicalSorter(deps)
    topo.prepare()
    print(f'Compiling {len(deps)} modules with {toolchain}', file=sys.stderr)
    jobs = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        while topo.is_active():
            for md in topo.get_ready():
                jobs[pool.submit(build, md)] = md
            done, _ = concurrent.futures.wait(jobs, return_when=concurrent.futures.FIRST_COMPLETED)
            for job in done:
                job.result()
                topo.done(jobs.pop(job))
    raw = subprocess.check_output([lean, '-j1', 'Ranges.lean'], env=env, cwd=audit, text=True)

lines = {md: file(md).read_text().splitlines() for md in targets}
explicit = {(md, i) for md, rows in lines.items() for i, s in enumerate(rows, 1)
            if re.search(r'\b(?:theorem|lemma)\s', s)}
found, occupied = {}, set()
for row in raw.splitlines():
    md, name, start, doc_start, end = row.split('\t')
    # Start at the line of the declaration name, excluding preceding doc comments.
    i, j = int(start), int(end)
    if (md, i) not in explicit:
        continue
    assert (md, i) not in found and 1 <= int(doc_start) <= i <= j <= len(lines[md])
    found[md, i] = (j, name)
    occupied.update((md, k) for k in range(i, j + 1))
assert found.keys() == explicit
assert sum(map(len, lines.values())) == 42204
assert (len(found), len({md for md, i in found}), len(occupied)) == (150, 50, 601)
print('module\tname_line\tlast_line\tlean_name')
for (md, i), (j, name) in sorted(found.items()):
    print(md, i, j, name, sep='\t')
print(f'{len(found)} theorem declarations, {len(occupied)} distinct lines, 50 of 116 files.', file=sys.stderr)
