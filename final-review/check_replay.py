"""Cross-check the Note 18 console transcript against the audit's registry map.

This check interprets the log. The authors' checker performs the proof replay.
Use the exit status and origin of the real job as well as the log.
"""
from collections import Counter
import csv
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]


def require(ok, message):
    if not ok:
        sys.exit('Unconfirmed: ' + message)


def check(path):
    log = path.read_text(encoding='utf-8-sig')
    log = re.sub(r'^\d{4}-\d\d-\d\dT[\d:.]+Z ', '', log, flags=re.M)
    lines = [line.strip() for line in log.splitlines() if line.strip()]
    results = [json.loads(line.removeprefix('CHECK_RESULT ')) for line in lines if line.startswith('CHECK_RESULT ')]
    require(results == [dict(exit_code=0, groups=[], project='pke-from-three-xors',
                             project_coverage='confirmed', scope='project', status='passed')],
            'missing or unsuccessful full-project result')
    require(not any(line.startswith(('FAIL ', 'CONTROL FAILED')) or
                    (line.startswith('GROUP ') and not line.endswith(' passed')) or
                    (line.startswith('DONE ') and line != 'DONE bad=0') for line in lines), 'failure in checker output')
    for expected in ('built 1408 of 1408 modules', 'built 37 of 37 modules',
                     'CONTROL the wrong proof was rejected',
                     'CONTROL the theorem restated as True was rejected',
                     'CONTROL the ill-typed definition was rejected'):
        require(lines.count(expected) == 1, expected)
    with (ROOT / 'results/map-all.tsv').open(encoding='utf-8', newline='') as f:
        entries = [r for r in csv.DictReader(f, delimiter='\t') if r['Note'] == '000018']
    groups = sorted({r['Group'] for r in entries})
    require(len(groups) == 4, 'wrong group count in source map')
    passed = re.findall(r'^GROUP (\S+) [0-9a-f]{16} passed$', log, re.M)
    require(sorted(passed) == groups, 'missing or repeated group')
    require(lines.count('DONE bad=0') == len(groups), 'group verdict missing')
    axioms = [set(line.split()[1:]) for line in lines if line.startswith('AXIOMS ')]
    allowed = {'propext', 'Classical.choice', 'Quot.sound'}
    require(len(axioms) == len(groups) and all(a <= allowed for a in axioms), 'axiom report')
    expected_names = {r['Name'] for r in entries if r['Role'] == 'theorems'}
    proofs = re.findall(r'^PASS (\S+) : (\S+) \(\d+ declarations replayed\)$', log, re.M)
    require(Counter(t for t, _ in proofs) == Counter(expected_names), 'named theorem list')
    registry = (ROOT / 'goldreich-verification/trace/Registry.md').read_text(encoding='utf-8')
    pairs = [tuple(re.findall(r'\[`([^`]+)`\]', row)) for row in registry.splitlines()
             if row.startswith('| ') and '[`' in row]
    require(len(pairs) == 22 and sorted(pairs) == sorted(proofs), 'theorem and statement pairs')
    steps = {r['Name'] for r in entries if r['Role'] == 'steps'}
    recorded_steps = Counter(re.findall(r'^PROOF-ONLY (\S+)', log, re.M))
    require(all(recorded_steps[name] == 1 for name in steps), 'missing or repeated supporting proof')
    # The driver prints each group in one block. Groups may finish in any order.
    block = []
    for line in lines:
        if line.startswith(('PASS ', 'PROOF-ONLY ')):
            block.append(line.split()[1])
        if line.startswith('GROUP '):
            group = line.split()[1]
            expected = {r['Name'] for r in entries if r['Group'] == group}
            require(expected <= set(block), f'missing or misplaced declaration in {group}')
            block.clear()
    print('Full-project verdict confirmed in the supplied transcript.')
    print('Compiled 1,408 project and dependency modules. Recompiled 37 statement-side modules in isolation.')
    print('Passed groups:', ', '.join(groups))
    print(f'Matched {len(proofs)} named theorem/statement pairs and all {len(steps)} registered supporting steps.')
    print('Reported axioms:', ', '.join(sorted(set.union(*axioms))))
    print('All three negative controls were rejected.')


if __name__ == '__main__':
    if len(sys.argv) != 2:
        sys.exit('Usage: python3 final-review/check_replay.py path/to/note18.log')
    check(Path(sys.argv[1]))
