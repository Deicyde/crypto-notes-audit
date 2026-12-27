"""Note 173, independent finite checks for the two readings of inner tables.

Python 3.10+, no packages or checkout required. Run without -O.
Only the tiny examples are enumerated. The family uses integer recurrences.
V counts declared variables, C clause identifiers, U unused variables.
The paper's formula size is V+C. Listing.toCNF counts 3*C literal slots.
"""
from collections import Counter
from itertools import permutations, product
from typing import NamedTuple


class Counts(NamedTuple):
    V: int
    C: int
    U: int = 0


def one_chain(q, K):
    # q links, two directions of each partner condition, ordered exclusions.
    return q * (2*K*(K+2) + 2*K*K*(K-1) + 2*K*K*q)


def lift(seed, q, M, spare):
    assert q >= 1 and M >= 1
    V, C, U = seed
    K = 10*M*q + 1
    B = V + 3*C
    T = 1 + V + C + (q-1 + 2*spare)*B
    colors = T*K*q
    values = V*K + 3*C*q*K
    links = B*q*(K*K + 2*K*(K+1))
    clauses = K*q + B*one_chain(q, K) + 6*C*q*K*K + C*K
    # Every previous unused variable has K new, unconstrained value entries.
    return Counts(colors + values + links, clauses, U*K + 2*spare*B*q*K)


def enumerate_tiny(q):
    """One variable x, one positive clause [x,x,x], M=1. Use all ordered triples."""
    K = 10*q + 1
    rows, colors = range(K), range(q)
    tags = ("x", 0, 1, 2)  # the variable chain, then the three occurrence chains
    declared, used, kinds = set(), set(), Counter()
    spare = set()

    def check(kind, *lits):
        triple = lits + (lits[-1],)*(3-len(lits))
        assert len(triple) == 3
        used.update(v for v, _ in triple)
        kinds[kind] += 1
        return triple

    # Enumerate all table and value variables independently of clause traversal.
    tables = ["root", "var", "clause"] + list(product(tags, range(q+1)))
    for X, r, w in product(tables, rows, colors):
        v = ("color", X, r, w)
        if isinstance(X, tuple) and X[1] in (0, q):
            spare.add(v)
        declared.add(v)
    for r in rows:
        declared.add(("value", r))
    for j, i, r in product(range(3), colors, rows):
        declared.add(("carry", j, i, r))

    def table(ch, i):
        if i == 0:
            return "var" if isinstance(ch, int) else "root"
        if i == q:
            return "clause" if isinstance(ch, int) else ("var" if ch == "x" else "extra")
        return ch, i

    def common(ch):
        # Only these three kinds of clauses are added by a new toVar chain.
        for i in colors:
            for r, s in product(rows, repeat=2):
                declared.add(("match", ch, i, r, s))
            for f, r in product((False, True), rows):
                def partner(s):
                    a, b = (r, s) if f else (s, r)
                    return "match", ch, i, a, b

                aux = [("aux", ch, i, f, r, j) for j in range(K+1)]
                declared.update(aux)
                yield check("split", (aux[0], False))
                yield check("split", (aux[-1], True))
                for s in rows:
                    yield check("split", (aux[s], True), (partner(s), True), (aux[s+1], False))
                for s, t in permutations(rows, 2):
                    yield check("exclude", (partner(s), False), (partner(t), False))
            for r, s, w, b in product(rows, rows, colors, (False, True)):
                yield check("color", (("match", ch, i, r, s), False),
                            (("color", table(ch, i), r, w), not b),
                            (("color", table(ch, i+1), s, w), b))

    for r, w in product(rows, colors):
        check("root", (("color", "root", r, w), r != 0 and r % q == w))
    for ch in tags:
        before = kinds.copy()
        triples = set(common(ch))
        assert len(triples) == sum((kinds-before).values()) == one_chain(q, K)
        if ch == "x":
            variable_chain = kinds-before
            target = triples
        del triples
    for j, i, r, s, b in product(range(3), colors, rows, rows, (False, True)):
        left = ("value", r) if i == 0 else ("carry", j, i-1, r)
        check("value", (("match", j, i, r, s), False), (left, not b),
              (("carry", j, i, s), b))
    for r in rows:
        check("row", *[(("carry", j, q-1, r), True) for j in range(3)])
    assert used == declared - spare
    paper, lean = [lift(Counts(1, 1), q, 1, s) for s in (False, True)]
    assert lean == Counts(len(declared), sum(kinds.values()), len(spare))
    assert paper == Counts(len(used), sum(kinds.values()))
    # Add one toVar chain for an unused prior variable, z. Map z to x.
    # Old triples stay fixed. No sameValue or row clause mentions z.
    def retract(v):
        kind, tag, *suffix = v
        if kind in ("aux", "match") and tag == "z":
            return kind, "x", *suffix
        if kind == "color" and tag == "extra":
            return kind, "var", *suffix
        if kind == "color" and isinstance(tag, tuple) and tag[0] == "z":
            return kind, ("x", tag[1]), *suffix
        return v

    assert all(retract(v) == v for v in used)
    extra = set(common("z"))
    assert len(extra) == one_chain(q, K)
    assert all(any(v[0] in ("aux", "match") and v[1] == "z" for v, _ in row) for row in extra)
    assert {tuple((retract(v), b) for v, b in row) for row in extra} == target
    print(f"Toy q={q}, M=1, K={K}. An extra variable chain maps onto the original one.")
    print("  paper", paper, " Lean", lean)
    print("  one variable chain, distinct ordered triples", dict(variable_chain))
    return paper, lean


def compare_second(pair, q, M):
    paper, lean = pair
    assert paper.C == lean.C and lean.V - paper.V == lean.U
    p, l = lift(paper, q, M, False), lift(lean, q, M, True)
    extra = lean.U * one_chain(q, 10*M*q + 1)
    assert l.C-p.C == extra
    print(f"  next lift q={q}, M={M}, K={10*M*q+1}")
    print("  paper", p, " Lean", l)
    print(f"  extra clause IDs {extra}, extra literal slots {3*extra}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so all checks execute.")
    toy = enumerate_tiny(1)
    compare_second(toy, 1, 1)
    enumerate_tiny(2)  # one genuine inner table per chain
    d, k, n = 1, 1, 2
    h = 8*n
    D = k*h
    m = D*h
    op = Counts(m*m + m*(m+1), m + m**3 + m*(m+2))
    pair = [lift(op, m, 2**14*D, s) for s in (False, True)]
    print(f"Named family d={d}, k={k}, n={n}. Counts only. OP({m})", op)
    print(f"  first lift q={m}, M={2**14*D}, K={10*(2**14*D)*m+1}")
    print("  paper", pair[0], " Lean", pair[1])
    compare_second(pair, k, 2**14*k)
