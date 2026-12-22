"""Finite wiring checks for note 172. Run with python3 circuit_test.py.

Independent Python model of CircuitBounds/Seeded/Circuits.lean:15–69.
No Lean import, theorem replay, or claim that the test circuits are extracted
from the proof. The small examples test wiring only. Arithmetic tests below
use illustrative constants, not certified values for the lifting theorem.
"""
from itertools import product

if not __debug__:
    raise SystemExit("Run without -O so that the checks are enabled.")

ZERO, ONE = ("const", 0), ("const", 1)


def bit(x, j):
    return (x >> j) & 1


class Circuit:
    def __init__(self, n, prefix=()):
        self.n = n
        self.gates = list(prefix)
        self.seeds = [i for i, gate in enumerate(prefix) if gate[0] == "seed"]

    def add(self, op, left=ZERO, right=ZERO):
        i = len(self.gates)
        for kind, x in (left, right):
            assert 0 <= x < {"gate": i, "input": self.n, "const": 2}[kind]
        if op == "seed":
            self.seeds.append(i)
        self.gates.append((op, left, right))
        return ("gate", i)

    def rhs(self, gate, row, values):
        def read(arg):
            kind, i = arg
            if kind == "gate":
                return values[i]
            return bit(row, i) if kind == "input" else i

        op, a, b = gate
        if op == "not":
            return 1 - read(a)
        if op == "and":
            return read(a) & read(b)
        assert op == "or"
        return read(a) | read(b)

    def run(self, row, seed, prefix=()):
        """Evaluate the suffix using supplied prefix values, even inconsistent ones."""
        values = list(prefix)
        for i in range(len(prefix), len(self.gates)):
            gate = self.gates[i]
            values.append(seed[i] if gate[0] == "seed" else self.rhs(gate, row, values))
        return values

    def constraints(self, row, target, claims):
        """Return each Γ separately. The output value is forced to f(row)."""
        assert len(claims) == len(self.gates) and self.gates[-1][0] != "seed"
        values = claims[:-1] + [bit(target, row)]
        return [g[0] == "seed" or values[i] == self.rhs(g, row, values)
                for i, g in enumerate(self.gates)]


def add_table(c, rows):
    """One seed per fixed row. A sum of disjoint seeded equality tests."""
    assert rows and len(set(rows)) == len(rows)
    acc = ZERO
    for addr in rows:
        assert 0 <= addr < 2**c.n
        term = c.add("seed")
        for j in range(c.n):
            x = ("input", j)
            literal = x if bit(addr, j) else c.add("not", x)
            term = c.add("and", term, literal)
        acc = c.add("or", acc, term)
    return acc


def universal_test(n):
    rows = range(2**n)
    u, v = Circuit(n), Circuit(n)
    u.add("or", ONE, ONE)
    add_table(v, rows)
    assert len(v.gates) <= 2 * (n + 1) * len(rows)
    changed = checks = 0
    for f in range(2**len(rows)):
        # One seed assignment for the entire truth table. Project all
        # other variables to the constants obtained on their own rows.
        seeds = {i: bit(f, r) for i, r in zip(v.seeds, rows, strict=True)}
        source_sat = True
        for row in rows:
            source_sat &= all(u.constraints(row, f, [0]))
            claims = v.run(row, seeds)
            assert claims[-1] == bit(f, row)
            projected = v.constraints(row, f, claims)
            assert all(projected)
            checks += len(projected)
        changed += not source_sat
    assert changed == 2**len(rows) - 1
    print(f"Universal table, n={n}, {len(v.gates)} nodes, {2**len(rows)} targets")
    print(f"  {checks} projected constraints true, {changed} UNSAT-to-SAT changes for U=1")


def selector_test():
    n = 3
    rows = range(2**n)
    addresses = (0, 2, 5, 7)
    w = Circuit(n)
    s = w.add("seed")
    a = w.add("not", ("input", 0))
    b = w.add("and", a, s)
    c = w.add("or", ("input", 1), ("input", 2))
    old = w.add("and", b, c)
    size = len(w.gates)
    v = Circuit(n, w.gates)
    choose = v.add("seed")
    table = add_table(v, addresses)
    take_old = v.add("and", v.add("not", choose), old)
    take_new = v.add("and", choose, table)
    v.add("or", take_old, take_new)
    added = len(v.gates) - size
    assert added <= 2 * (n + 1) * len(addresses) + 5

    # Test both selector modes on all global seed assignments and rows.
    for bits in product((0, 1), repeat=len(v.seeds)):
        seed = dict(zip(v.seeds, bits, strict=True))
        programmed = dict(zip(addresses, bits[2:], strict=True))
        for row in rows:
            expected = programmed.get(row, 0) if bits[1] else w.run(row, seed)[-1]
            assert v.run(row, seed)[-1] == expected

    # Project W's non-output nodes to themselves (seed at row zero),
    # its former output to f(row), and the fresh seed bits to zero.
    # The new non-seed gates only read the former output from W, so
    # their projected values can be computed BEFORE enumerating y.
    # All 16 local valuations extend to global assignments by using
    # the chosen seed on every row. Unused output slots never enter Γ.
    zeros = dict.fromkeys(v.seeds[len(w.seeds):], 0)
    cases = inconsistent = 0
    for f in range(2**len(rows)):
        for row in rows:
            prefix = [0] * (size - 1) + [bit(f, row)]
            suffix = v.run(row, zeros, prefix)[size:]
            assert suffix[-1] == bit(f, row)
            for values in product((0, 1), repeat=size - 1):
                original = w.constraints(row, f, list(values) + [0])
                projected = v.constraints(row, f, list(values) + [bit(f, row)] + suffix)
                assert projected[:size] == original
                assert all(projected[size:])
                inconsistent += not all(original)
                cases += 1
    assert 0 < inconsistent < cases
    print(f"Selector, n={n}, {size} old and {added} new nodes, {len(addresses)} programmed rows")
    print(f"  Both modes passed for {2**len(v.seeds)} seed assignments on all {len(rows)} rows")
    print(f"  {cases} target/row/valuation cases, {inconsistent} violating an old constraint")
    print(f"  {size * cases} copied constraints matched, {added * cases} new constraints true")


def arithmetic():
    n, h = 64, 2**16
    print("Size arithmetic only. C values are illustrative, not verified lifting constants.")
    for C in (1, 65536):
        # d = 1. Even u = 1 leaves room for a full table. A lookup
        # source at t = C h² still fits using its proved upper bound.
        table = 2 * (n + 1) * 2**n
        smallest = (C * h)**10
        u_max = 84 * (C * h**2 + 1) * (n + 1)
        largest = smallest * u_max
        assert 2**n < table <= smallest <= largest
        assert largest.bit_length() <= h  # implies strictly below 2^h
        print(f"  C={C}, n={n}, h={h}, d=1: bit lengths of table bound, budgets at u=1 and u_max")
        print(f"    {table.bit_length()}, {smallest.bit_length()}, {largest.bit_length()} (fit 2^h, exceed 2^n)")

    # Separate selector calculation in the shared h = n regime.
    # Lifting.lean:54–57,90–96 chooses C1 at least 28 above the
    # stack constant. Here only the arithmetic of the spare room is tested.
    h = n = 1024
    for C1 in (29, 65536):
        B = (C1 - 1) * h
        u_max = 84 * (C1 * h**2 + 1) * (n + 1)
        for u in (1, u_max):
            m = u + n
            extra = 2 * (n + 1) * m + 5
            budget = (C1 * h)**10 * u
            gap = budget - B**10 * u
            assert m <= 2**n and budget.bit_length() <= n
            assert extra <= 13 * h**2 * u < h**10 * u <= gap
        print(f"  Selector C1={C1}, h=n={n}, d=1: m=u+n rows fit the gap at u=1 and u_max")


if __name__ == "__main__":
    print("Small wiring examples only. Independent Python model, not a Lean check.")
    universal_test(3)
    selector_test()
    arithmetic()
    print("All checks passed.")
