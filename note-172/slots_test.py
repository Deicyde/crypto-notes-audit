"""Exhaustive wiring and local extension test at n=2, t=1.

The small circuit illustrates the mechanism. It does not meet the asymptotic
size hypothesis of Theorem 10.3. See the separate general argument.
"""
from itertools import product
from circuit_test import Circuit, ZERO, bit


def build(n, m):
    c = Circuit(n)
    acc = ZERO
    for _ in range(m):
        active = c.add("seed")
        for j in range(n):
            seed = c.add("seed")
            x = ("input", j)
            both = c.add("and", seed, x)
            neither = c.add("and", c.add("not", seed), c.add("not", x))
            eq = c.add("or", both, neither)
            active = c.add("and", active, eq)
        acc = c.add("or", acc, active)
    assert len(c.gates) == (7*n + 2)*m
    return c


def possible_outputs(c):
    for assignment in product((0, 1), repeat=len(c.seeds)):
        seeds = dict(zip(c.seeds, assignment, strict=True))
        yield tuple(c.run(row, seeds)[-1] for row in range(2**c.n))


def main():
    n, t = 2, 1
    rows, m = range(2**n), 2*t+1
    c = build(n, m)
    extended = Circuit(n, c.gates)
    b = extended.add("seed")
    extended.add("or", ("gate", len(c.gates)-1), b)
    old, new = set(possible_outputs(c)), set(possible_outputs(extended))
    ones = (1,) * len(rows)
    assert len(old) == 15 and new == old | {ones} and ones not in old
    print(f"n={n}, t={t}, slots={m}. Source {len(c.gates)} nodes, with switch {len(extended.gates)} nodes.")
    print(f"Enumerated {2**len(c.seeds)} and {2**len(extended.seeds)} seed settings.")
    print(f"Source realizes {len(old)} of 16 targets. With switch {len(new)} of 16. New target {ones}.")

    # For each partial matching, store the ordinary evaluation of every row.
    stores = []
    for table in product([None, *rows], repeat=m):
        occupied = [a for a in table if a is not None]
        if len(set(occupied)) != len(occupied):
            continue
        bits = []
        for a in table:
            bits.append(int(a is not None))
            bits.extend(bit(a or 0, i) for i in range(n))
        seeds = dict(zip(c.seeds, bits, strict=True))
        values = [c.run(a, seeds) for a in rows]
        for a in rows:
            assert values[a][-1] == (a in occupied)
            if a in occupied:
                assert all(c.constraints(a, 15, values[a]))
        stores.append((table, values))
    # Retain the value of any one wire on a previously matched row. For
    # every requested new row there must be a store covering both rows
    # with the same remembered answer. This is the local-consistency check.
    tests = 0
    for table, values in stores:
        for a in rows:
            if a not in table:
                continue
            for j, answer in enumerate(values[a]):
                for requested in rows:
                    assert any(a in s and requested in s and v[a][j] == answer for s, v in stores)
                    tests += 1
    print(f"Checked {len(stores)} partial matchings and {tests} single-wire extension cases.")
    print("All checks passed.")


if __name__ == "__main__":
    main()
