"""Exact finite tests for private-coin records, including repeat speakers."""
from collections import Counter
from fractions import Fraction
from itertools import product

assert __debug__
bits = (0, 1)
pairs = tuple(product(bits, repeat=2))
# Independent private laws P[1] = 2/3 and P[1] = 1/4. Denominator 12.
weight = {r: (1, 2)[r[0]] * (3, 1)[r[1]] for r in pairs}
assert sum(weight.values()) == 12
# -1 denotes nobody. The controlled set can grow but has size at most one.
tables = []
for root, left, right in product((-1, 0, 1), repeat=3):
    if root != -1 and (left != root or right != root):
        continue
    for send in product(bits, repeat=3):
        tables.append(((root, left, right), send))


def study(first, children):
    def run(r, control, send):
        a = send[0] if control[0] == 0 else first[r[0]]
        j, f = children[a]
        b = send[a+1] if control[a+1] == j else f[r[j]]
        return (a, b)

    def law(rows):
        counts = Counter()
        for row, w in rows:
            counts[row] += w
        return counts

    honest = {r: run(r, (-1,)*3, (0,)*3) for r in pairs}
    weights = law((honest[r], weight[r]) for r in pairs)
    support = [set() for _ in range(3)]
    for a, b in weights:
        support[0].add(a)
        support[a+1].add(b)
    who = (0, children[0][0], children[1][0])

    def legal(C, msg):
        return all(not opts or C[h] != who[h] or msg[h] in opts
                   for h, opts in enumerate(support))

    nvalid = nglobal = fixes = minimum = 0
    for C, msg in tables:
        records = {r: run(r, C, msg) for r in pairs}
        valid = all(y in weights for y in records.values())
        allowed = legal(C, msg)
        nvalid += valid
        nglobal += allowed
        assert not allowed or valid
        filled = tuple(v if not opts or v in opts else min(opts)
                       for v, opts in zip(msg, support))
        assert legal(C, filled)
        assert valid == all(run(r, C, filled) == records[r] for r in pairs)
        if not valid:
            continue
        fixes += not allowed
        for r, y in records.items():
            explanations = [w for w in pairs if honest[w] == y]
            needed = {j for j in bits if all(w[j] != r[j] for w in explanations)}
            assert needed <= {C[1+y[0]]}
            for anchor in explanations:
                repaired = tuple(anchor[j] if j in needed else r[j] for j in bits)
                assert honest[repaired] == y
                minimum += 1
        # Compare the original private draws with honest conditional kernels.
        # The public tree only sees the messages. A controlled choice is fixed.
        for (a, b), w in weights.items():
            denominator = sum(v for (x, _), v in weights.items() if x == a)
            p = Fraction(denominator, 12) if C[0] != 0 else int(filled[0] == a)
            q = Fraction(w, denominator) if C[a+1] != who[a+1] else int(filled[a+1] == b)
            mass = sum(weight[r] for r in pairs if records[r] == (a, b))
            assert p*q == Fraction(mass, 12)
    return nvalid, nglobal, fixes, minimum


nodes = tuple(product(bits, pairs))
cases = [study(first, children) for first in pairs for children in product(nodes, repeat=2)]
valid, allowed, gap, repairs = map(sum, zip(*cases))
assert valid > allowed > 0 and valid == allowed + gap
print('two-message trees', len(cases), 'tables per tree',len(tables), 'pairs',len(cases)*len(tables))
print('honest explanations for all records',valid,'allowed on every branch',allowed,'difference',gap)
print('minimum-change witnesses',repairs,'conditional transcript laws',valid)
