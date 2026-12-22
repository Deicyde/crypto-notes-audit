"""Recount published baseline, excluding controls, emulators, and separate byte tests.
Usage: python3 tally.py path/to/notes/000015-processor-model
"""
from pathlib import Path
import csv
import re
import sys

note = Path(sys.argv[1])
pattern = re.compile(r'^(forms that the notes use|listed and generated forms|SVE (?:at|read for any length, at) \d+ bits): (\d+) forms, (\d+) run, (\d+) absent, (\d+) without a meaning, (\d+) states \((\d+) faults in both, (\d+) in the model only\), (\d+) differ$')
rows = []
for line_number, line in enumerate((note / 'results/processors.txt').read_text().splitlines(), 1):
    if line.startswith('== '):
        name = line[3:]
    if match := pattern.fullmatch(line):
        suite = match[1]
        forms, run, absent, unmodeled, states, faults, stricter, differing = map(int, match.groups()[1:])
        assert run + absent == forms
        assert states == run * (48 if suite.startswith('forms that') else 96 if suite.startswith('SVE') else 24)
        rows.append((line_number, name, suite, forms, run, absent, unmodeled, states, faults, stricter, differing))
assert len(rows) == 28 and len(set(r[1] for r in rows)) == 12
with open('processor-counts.csv','w',newline='') as fd:
    writer = csv.writer(fd)
    writer.writerow(['line','processor','suite','forms','run','absent','unmodeled','recorded states','processor faults','model stricter','forms marked different'])
    writer.writerows(rows)
for label, data in [('all baseline', rows), ('forms that the notes use',[r for r in rows if r[2].startswith('forms that')]), ('listed and generated',[r for r in rows if r[2].startswith('listed')]), ('SVE',[r for r in rows if r[2].startswith('SVE')])]:
    print(f'{label}: {len(data)} rows across {len(set(r[1] for r in data))} processors')
    print('   states, processor faults, stricter, forms marked different:',*[sum(r[i] for r in data) for i in range(7,11)])
print('By processor (states, stricter, forms marked different)')
for p in dict.fromkeys(r[1] for r in rows):
    print(p, *[sum(r[i] for r in rows if r[1] == p) for i in [7,9,10]])
