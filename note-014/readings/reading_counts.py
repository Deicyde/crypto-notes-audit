"""Reconcile the two reading reports in note 14, without inspecting any algorithms.

Run with Python 3.10 or newer: python3 reading_counts.py path/to/notes/000014-standards
Pinned source: anthropics/crypto-notes at a9d52cd52f439085d5bcb306a8c318cd258878e9.
"""
from collections import Counter
from pathlib import Path
import csv
import sys


def rows(path):
    with path.open(encoding='utf-8', newline='') as f:
        header = None
        for number, fields in enumerate(csv.reader(f, delimiter='\t', quoting=csv.QUOTE_NONE), 1):
            if not fields or fields[0].startswith('#'):
                continue
            if header is None:
                header = fields
                assert header[0] == 'document'
                continue
            assert len(header) == len(fields)
            yield number, fields[0], dict(zip(header[1:], map(int, fields[1:])))


def check(note):
    clauses, sentences = Counter(), Counter()
    docs, too_large, too_small, more_groups = set(), [], [], []
    totals = Counter()
    print('results/clauses.tsv')
    print('line  document    first  second  both  excess  final  second-minus-final')
    for line, doc, r in rows(note / 'results/clauses.tsv'):
        assert doc not in docs
        docs.add(doc)
        clauses.update(r)
        a, b, overlap = r['listed first'], r['listed second'], r['in both']
        final = sum(r[k] for k in ('present', 'refuted', 'defined', 'stated', 'wrong'))
        excess = max(0, overlap - min(a, b))
        if excess:
            too_large.append((line, doc))
        if final < b:
            too_small.append((line, doc))
        if excess or final < b:
            print(f'{line:4}  {doc:<10}  {a:5}  {b:6}  {overlap:4}  {excess:6}  {final:5}  {b-final:18}')
        totals.update(excess=excess, shortfall=max(b - final, 0), final=final,
                      implied_merges=a + b - overlap - final)
    assert len(docs) == 88
    assert clauses == {'listed first': 1616, 'listed second': 1776, 'in both': 1250,
                       'planted': 57, 'planted found': 52, 'present': 209, 'refuted': 133,
                       'defined': 737, 'stated': 974, 'wrong': 2}
    assert totals == {'excess': 37, 'shortfall': 41, 'final': 2055, 'implied_merges': 87}
    assert len(too_large) == 9 and len(too_small) == 10
    print('All 88 documents: 1616 + 1776 - 1250 - 87 = 2055 final items.')
    print('Nine documents exceed min(first, second) by a combined 37.')
    print('Ten documents have fewer final items than second-list entries, by a combined 41.')
    print('The 37 and 41 are overlapping descriptions of the data. Do not add them.')
    print('These checks test ordinary set overlap and whether all second-list items remain distinct.')
    print('An item-level mapping could explain different counting units. No revised estimate follows.')

    print('\nresults/sentences.tsv')
    print('line  document    missing  groups-defined  groups-stated')
    for line, doc, r in rows(note / 'results/sentences.tsv'):
        docs.remove(doc)
        sentences.update(r)
        assert r['sentences'] == sum(r[k] for k in ('enforced', 'declared', 'no condition', 'missing'))
        defined, stated = r['groups defined'], r['groups stated']
        if defined + stated > r['missing']:
            more_groups.append((line, doc, r['missing']))
            print(f"{line:4}  {doc:<10}  {r['missing']:7}  {defined:14}  {stated:13}")
    assert not docs
    assert sentences == {'sentences': 13629, 'enforced': 5208, 'declared': 1971,
                         'no condition': 6049, 'missing': 401, 'groups planted': 61,
                         'groups defined': 119, 'groups stated': 64}
    assert len(more_groups) == 7
    assert [doc for _, doc, n in more_groups if not n] == ['Fips180', 'Rfc10024', 'Rfc9861']
    print('All 88 sentence rows balance. 401 sentences are marked missing, 183 groups defined or stated.')
    print('Seven documents have more non-planted groups than missing sentences. Three have zero missing.')
    print('A sentence may contain several conditions. These counts do not disclose a grouping rule.')


if __name__ == '__main__':
    check(Path(sys.argv[1]))
