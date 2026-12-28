"""Finite semantic checks for the depth-one argument. No external packages."""
from itertools import product
from collections import Counter

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")


def main():
    # Each eight-bit mask records a set of assignments.
    assignments = list(product((0, 1), repeat=3))
    universe = (1 << len(assignments)) - 1
    patterns = list(product((None, 0, 1), repeat=3))

    def support(p):
        return sum(1 << i for i, b in enumerate(p) if b is not None)

    def conjunction(p):
        return sum(1 << j for j, a in enumerate(assignments)
                   if all(b is None or b == a[i] for i, b in enumerate(p)))

    # All 12 signed width-two clauses. Each forbids one two-bit pattern.
    rows = [(support(p), universe ^ conjunction(p)) for p in patterns if p.count(None) == 1]
    assert len(rows) == 12
    # A single term or its complement, including the constants.
    tests = [(support(p), flip ^ conjunction(p)) for p in patterns for flip in (0, universe)]
    # Fix each variable with probability 1/4, either bit with probability 1/8.
    restrictions = [(7 ^ support(p), conjunction(p), 6 ** p.count(None)) for p in patterns]
    assert sum(weight for _, _, weight in restrictions) == 8**3
    for used, truth in tests:
        weight = sum(w for _, allowed, w in restrictions if 0 < allowed & truth < allowed)
        assert weight <= 7 ** used.bit_count() * 8 ** (3 - used.bit_count())

    masks = [universe]
    unique = [0]
    drops = [[]]
    for core in range(1, 1 << len(rows)):
        ids = [j for j in range(len(rows)) if core >> j & 1]
        masks.append(masks[core ^ (1 << ids[0])] & rows[ids[0]][1])
        occurs = Counter(i for j in ids for i in range(3) if rows[j][0] >> i & 1)
        unique.append(sum(1 << i for i, cnt in occurs.items() if cnt == 1))
        drops.append([masks[core ^ (1 << j)] for j in ids])
    minimal = exposed = total = 0
    for live, allowed, _ in restrictions:
        for used, truth in tests:
            bad = allowed & (universe ^ truth)
            for root, private, removed in zip(masks, unique, drops):
                total += 1
                if not (bad & root) and all(bad & r for r in removed):
                    minimal += 1
                    if private & live:
                        exposed += 1
                        assert private & live & ~used == 0
                        assert 0 < allowed & truth < allowed
    print(f"{len(rows)} possible clauses, {len(masks)} clause sets, {len(restrictions)} restrictions")
    print(f"{len(tests)} term and clause descriptions meet the exact survival bound")
    print(f"{total} triples, {minimal} minimal implications, {exposed} with live private variables")
    print(f"{masks.count(0)} clause sets are unsatisfiable before restriction")


if __name__ == "__main__":
    main()
