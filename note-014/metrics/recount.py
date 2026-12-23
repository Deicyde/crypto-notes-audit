"""Recount the standards evidence table, using the pinned generator and its inputs."""
from collections import Counter
from pathlib import Path
import re
import subprocess
import sys

if not __debug__:
    raise SystemExit('Enable Python assertions.')
root = Path(sys.argv[1]).resolve()
pin = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'
assert subprocess.check_output(['git', '-C', root, 'rev-parse', 'HEAD'], text=True).strip() == pin
subprocess.run(['git', '-C', root, 'diff', '--quiet', pin, '--', 'notes/000014-standards'], check=True)
note = root / 'notes/000014-standards'
sys.path.insert(0, str(note / 'tools'))
sys.dont_write_bytecode = True
import table  # upstream table.py sets the working directory to the note

docs = {r['document']: table.document(r) for r in table.tsv('tools/documents.tsv')}
published = (note / 'DOCUMENTS.md').read_text()
ranks, labels = {}, {}
for line in published.splitlines():
    if m := re.match(r'^\*\*([ABCD])\. ', line):
        rank = m[1]
    if m := re.search(r'\]\(lean/Standards/(\w+)\.lean\), ', line):
        assert m[1] not in ranks
        ranks[m[1]] = rank
    if m := re.search(r'\[(alike|other form)\]\(second/lean/Standards/(\w+)Second\.lean\)', line):
        labels[m[2]] = m[1]
assert len(docs) == 88 and ranks == {doc: d['rank'] for doc, d in docs.items()}
assert Counter(ranks.values()) == {'A': 34, 'B': 38, 'C': 13, 'D': 3}

# Retain the generator's exact comment, whitespace and short-line conventions,
# so that the only changed choice is when the comparison is rounded.
def normalized(p):
    text = re.sub(r'/-.*?-/|--[^\n]*|Second', '', p.read_text(), flags=re.S)
    return [' '.join(s.split()) for s in text.split('\n')
            if len(s.strip()) > 12 and not re.match(r'import|open|namespace|end |variable', s)]

rounded, exact = set(), set()
for doc, d in docs.items():
    if d['shared'] is None:
        assert doc not in labels
        continue
    first = set(normalized(note / f'lean/Standards/{doc}.lean'))
    second = normalized(note / f'second/lean/Standards/{doc}Second.lean')
    n, total = sum(s in first for s in second), len(second)
    assert d['shared'] == round(100 * n / total)
    assert labels[doc] == ('alike' if d['shared'] >= 20 else 'other form')
    if d['shared'] >= 20:
        rounded.add(doc)
    if 5 * n >= total:
        exact.add(doc)
    if (doc in rounded) != (doc in exact):
        print(f'{doc}: {n}/{total} = {100*n/total:.6f}%, rounded {d["shared"]}%, need {(total+4)//5} lines')
        assert (n, total) == (124, 634)
assert len(labels) == 71 and len(rounded) == 15 and len(exact) == 14
assert exact < rounded and rounded - exact == {'Sp800186'}
print(f'Second texts: {len(labels)}. Rounded threshold: {len(rounded)}. Exact threshold: {len(exact)}.')

counts, buckets = Counter(), Counter()
for f in sorted((note / 'references').glob('*/claims.lock')):
    entries = f.read_text().splitlines()
    assert f.read_bytes().count(b'\n') == len(entries)
    for line in entries:
        _, name = line.split()
        prefix, doc, *_ = name.split('.')
        assert prefix == 'Agree'
        counts[doc] += 1
        buckets[ranks.get(doc, 'other')] += 1
    print(f'{f.parent.name}: {len(entries)} claim records')
assert sum(buckets.values()) == 1462 and buckets == {'A':1383, 'B':2, 'C':27, 'other':50}
assert all(counts[doc] for doc in docs if ranks[doc] == 'A')
excluded = {d: counts[d] for d in docs if ranks[d] != 'A' and counts[d]}
assert excluded == {'Sp80038aAdd': 2, 'Rfc8645': 27}
print('All 34 A documents have entries. By namespace: A 1383, B 2, C 27, other 50.')
for doc in sorted(excluded):
    print(f'{doc}: rank {ranks[doc]}, {counts[doc]} records.')
# Both comparison modules are leaves. No other Agree module imports them.
for f in (note / 'references/verified-garbage/Agree').rglob('*.lean'):
    assert not re.search(r'(?m)^\s*(?:public\s+)?import\s+Agree\.(Rfc8645|Sp80038aAdd)\b', f.read_text())
print('No imports of either excluded comparison module in the verified-garbage agreement files.')
files = []
for doc, d in docs.items():
    main = note / f'lean/Standards/{doc}.lean'
    req = main.with_suffix('') / 'Requirements.lean'
    sources = [main] + ([req] if req.exists() else [])
    assert d['lines'] == sum(s.read_bytes().count(b'\n') for s in sources)
    files.extend(sources)
assert len(files) == 116 and sum(d['lines'] for d in docs.values()) == 42204
print('Raw line count: 42,204 over 88 main files and 28 requirements files.')
