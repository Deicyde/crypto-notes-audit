"""Independently construct and verify the fifty subspaces in binary dimension six."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path


def mul(x, y):
    # GF(4) in the polynomial basis (1, a) with a² = a+1.
    z = (x if y & 1 else 0) ^ (x << 1 if y & 2 else 0)
    return z ^ 7 if z & 4 else z


def trace(x):
    return x ^ mul(x, x)


def spread():
    # W is stored as two base-four digits, low digit first.
    return {frozenset((x | (mul(x, a) << 2)) for x in range(4)) for a in range(4)} | {
        frozenset(y << 2 for y in range(4))
    }


def symplectic(x, y):
    # Bits zero and one hold the e and f coefficients respectively.
    a, b = (x >> 2) & 3, x >> 4
    c, d = (y >> 2) & 3, y >> 4
    return ((x & (y >> 1)) ^ (y & (x >> 1))) & 1 ^ trace(mul(a, d) ^ mul(b, c))


def span(a, b, c=0):
    return frozenset({0, a, b, a ^ b, c, a ^ c, b ^ c, a ^ b ^ c})


def planes():
    # Enumerate all Lagrangians from triples. This does not use the lifting argument.
    sols = set()
    for a, b, c in combinations(range(1, 64), 3):
        if a ^ b == c or symplectic(a, b) or symplectic(a, c) or symplectic(b, c):
            continue
        sols.add(span(a, b, c))
    return sols


def build():
    e = 1
    parts = spread()
    assert len(parts) == 5 and set.union(*(set(t) for t in parts)) == set(range(16))
    assert all(len(t) == 4 and all(not symplectic(a << 2, b << 2)
                                   for a, b in product(t, repeat=2)) for t in parts)
    all_planes = planes()
    assert len(all_planes) == 135
    with_e, away, removed = set(), set(), set()
    for plane in all_planes:
        proj = frozenset(x >> 2 for x in plane if not symplectic(e, x))
        assert len(proj) == 4
        if e in plane:
            (removed if proj in parts else with_e).add(plane)
        elif proj in parts:
            away.add(plane)
    assert [len(with_e), len(away), len(removed)] == [10, 40, 5]
    print(f"Lagrangians {len(all_planes)}, retained through e {len(with_e)}, retained away {len(away)}, removed {len(removed)}")
    family = with_e | away
    lines = {span(a, b) for a, b in combinations(range(1, 64), 2) if not symplectic(a, b)}
    assert len(lines) == 315
    for label, subfamily in (("55 planes", family | removed), ("50 planes", family)):
        counts = Counter(sum(line <= plane for plane in subfamily) for line in lines)
        assert 0 not in counts
        print(f"{label}, multiplicities on 315 isotropic lines {sorted(counts.items())}")
    return sorted(tuple(sorted(plane)) for plane in family)


def orthogonal(x, y):
    # This is the ordinary dot product, independent of the symplectic form.
    return (x & y).bit_count() % 2 == 0


def test():
    rows = build()
    assert len(rows) == len(set(rows)) == 50
    boxes = []
    for plane in rows:
        assert len(plane) == 8 and 0 in plane and all((x ^ y) in plane for x, y in product(plane, repeat=2))
        dual = tuple(y for y in range(64) if all(orthogonal(x, y) for x in plane))
        assert len(dual) == 8
        boxes.append((plane, dual))
    multiplicity = Counter((x, y) for s, t in boxes for x, y in product(s, t))
    zeros = {(x, y) for x, y in product(range(64), repeat=2) if orthogonal(x, y)}
    assert set(multiplicity) == zeros and len(zeros) == 2080
    flags = Counter(count for (x, y), count in multiplicity.items() if x and y)
    assert sum(flags.values()) == 1953
    print(f"Standard dot product, all 4096 entries checked, {len(zeros)} zeros, 1953 nonzero flags")
    print(f"Flag multiplicities {sorted(flags.items())}")
    # Read the literal witness from the Lean source, without executing it.
    import ast
    src = Path(__file__).with_name("Fifty.lean").read_text(encoding="utf-8")
    witness = ast.literal_eval(src.split("def boxes : List Box :=", 1)[1].split("-- end boxes", 1)[0].strip())
    assert witness == [(list(s), sum(1 << y for y in t)) for s, t in boxes]
    print("All 50 listed Lean rectangles match the independently generated planes and their dot-product annihilators.")


if __name__ == "__main__":
    test()
