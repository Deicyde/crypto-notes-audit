"""Small exhaustive checks of the layout and objective, independent of Lean."""
from fractions import Fraction
from itertools import combinations, product

V, L, B = 4, 2, 2
triples = list(combinations(range(V), 3))
sign = [(0,1,0), (1,0,0), (0,0,1), (1,1,1)]
slots = V * L * B
core_size = len(triples) * B**3
bits = lambda n: product(range(2), repeat=n)


def val(P, literal, x):
    names, signs = literal
    count = sum(x[i] == s for i, s in zip(names, signs, strict=True))
    return (count > 0) if P == 'SAT' else (count % 2 == 1)


def count(P, clauses, x):
    return sum(val(P, clause, x) for clause in clauses)


def build(t):
    return [(tuple((v*L+t[v])*B+b for v, b in zip(c, labels, strict=True)), s)
            for c, s in zip(triples, sign, strict=True) for labels in bits(3)]


def fillers(r):
    yield from (((p, p+1, slots), (1,1,1)) for p in range(0, slots, 2))
    yield from (((slots, slots+1, h), (1,1,1)) for h in range(slots+2, slots+r))


for pred in ['SAT','XOR']:
    orig = list(zip(triples, sign, strict=True))
    opt = max(count(pred, orig, x) for x in bits(V))
    instances = rows = assignments = 0
    for t in bits(V):
        core = build(t)
        assert len(core) == core_size
        # The entire core depends on only 8 active bits for each t.
        for y in bits(V*B):
            x = [y[v*B+b] for v in range(V) for j in range(L) for b in range(B)]
            total = sum(count(pred, orig, [y[v*B+s[v]] for v in range(V)]) for s in bits(V))
            assert count(pred, core, x) * B**V == total * B**3
            assert count(pred, core, x) <= opt * B**3
            assignments += 1
        for r in range(3, B*L+3):
            extra = list(fillers(r))
            J = core + extra
            D = len(extra)
            sets = {frozenset(c) for c, _ in J}
            assert len(sets) == len(J) and all(len(u) == 3 for u in sets)
            assert set.union(set(), *sets) == set(range(slots+r))
            instances += 1
            for table in bits(V*L):
                z = [table[v*L+t[v]] for v in range(V)]
                x = [u for u in table for _ in range(B)] + [1]*r
                w = Fraction(count(pred, J, x), len(J))
                assert ((core_size+D)*w-D)/core_size == Fraction(count(pred, orig, z), len(orig))
                rows += 1
    print(pred, instances, 'simple layouts using every name,', assignments,
          'core assignments,', rows, 'affine row identities')
