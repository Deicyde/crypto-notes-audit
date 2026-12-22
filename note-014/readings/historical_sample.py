"""Check the historical row-sample weights against the published clause tables."""
from collections import Counter, defaultdict
from pathlib import Path
import csv
import subprocess
import sys

note = Path(sys.argv[1]).resolve()
def rows(path):
    with path.open(encoding='utf-8') as f:
        yield from csv.DictReader(f, delimiter='\t', quoting=csv.QUOTE_NONE)

sample = [r for r in rows(note/'results/reading.tsv') if r['test'] == 'sample']
assert len(sample) == 400
shares = Counter(r['document'] for r in sample if r['kind'] == 'defined')
assert len(shares) == 88 and sum(shares.values()) == 300
weights = defaultdict(set)
for r in sample:
    weights[r['document'] if r['kind'] == 'defined' else 'other'].add(r['weight'])
assert weights['other'] == {'21.11'}
historical = {}
for doc, n in shares.items():
    w, = weights[doc]
    # Given a document draw of n entries and printed weight w, find every
    # integer population that could have produced w via tools/reading.py:32.
    values = [m for m in range(n, int(n * (float(w) + 1)) + 1) if f'{m / n:.2f}' == w]
    historical[doc], = values
assert sum(historical.values()) == 1993
share = dict.fromkeys(sorted(shares), 1)
while sum(share.values()) < 300:
    chosen = max(share, key=lambda d: historical[d]**2 / (share[d] * (share[d] + 1)))
    share[chosen] += 1
assert share == dict(shares)
current = Counter((p.parent.name, r['clause'], r['kind'])
                  for p in (note/'lean/Standards').glob('*/clauses.tsv') for r in rows(p))
now = Counter()
for (_, _, kind), n in current.items():
    now[kind] += n
assert (now['defined'], now['guidance']+now['omitted']) == (2397,1792)
missing = [(i, r['document'],r['clause'],r['kind']) for i,r in enumerate(rows(note/'results/reading.tsv'),2)
           if r['test']=='sample' and not current[r['document'],r['clause'],r['kind']]]
assert len(missing) == 19
print('Historical sample weights imply 1993 defined and 2111 other eligible rows.')
print('The shares match the historical populations in all 88 documents.')
print('Published tables have 2397 defined and 1792 other eligible rows.')
for seed in [0,1]:
    raw = subprocess.check_output([sys.executable, str(note/'tools/reading.py'), 'draw', str(seed)], text=True)
    drawn = list(csv.DictReader(raw.splitlines(), delimiter='\t'))
    assert {r['weight'] for r in drawn if r['kind'] != 'defined'} == {'17.92'}
    this_share = Counter(r['document'] for r in drawn if r['kind']=='defined')
    changed = sum(shares[d] != this_share[d] for d in shares)
    assert changed == 27
    print(f'Draw seed {seed}: {changed} documents get a different defined-row allocation. Other weight 17.92 vs 21.11.')
print('19 sample rows without a matching document, clause and kind in the published tables:')
for row in missing:
    print(*row, sep='\t')
print('SOUNDNESS.md:96 describes corrections after review. This is a reproducibility distinction.')
