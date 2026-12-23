"""Enumerate a 510-position product test and check all assignments to its four names.

Usage: python3 ideal_gadget.py /path/to/crypto-notes
This specializes the printed equations and graph costs. It does not run Lean.
"""
from collections import Counter
from itertools import product
from pathlib import Path
import sys


def check_source(source):
    root = source / "notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection"
    fragments = {
        "Equations.lean": ["var : Fin n → U", "∑ i, A (E.var i) ≠ E.rhs"],
        "Parity/First.lean": [
            "return ⟨![(x, p), (x, p + Aff.times l l')], 0⟩",
            "| product => 88",
        ],
        "Parity/Cubes.lean": [
            "toFun ν := ((τ ν * t) • h, ∑ i, ν i • p i)",
            "let t ← unif F",
            "let p ← unif (Fin 8 → Quad (Fin 4 → F))",
        ],
        "Parity/Scattering.lean": ["fun i c => E.var i + z i c"],
        "Graphs/Network.lean": ["| aux x, var u => #{i | (eqn x.1).2.var i = u}"],
        "Graphs/Gadget.lean": ["min (w + (n - i)) (n - w + i)"],
    }
    for name, pieces in fragments.items():
        text = (root / name).read_text()
        for piece in pieces:
            assert piece in text, (name, piece)


def main():
    if not __debug__:
        raise SystemExit("Run Python with assertions enabled.")
    check_source(Path(sys.argv[1]))
    # Represent the functions 0, q, 1, 1+q by masks 0,1,2,3. Here q is a
    # nonconstant linear function and the symbol 1 denotes the constant one.
    # The product test p=0, l=l'=1 reads the names 0 and 1. For both cubes
    # t=0 fixes the point, and only the first offset form q is nonzero.
    names = [base ^ (label & 1) for base in (0, 2) for label in range(1, 256)]
    multiplicity = Counter(names)
    assert multiplicity == {0: 127, 1: 128, 2: 127, 3: 128}
    print("Positions", len(names), "multiplicities in order 0, q, 1, 1+q", list(multiplicity[i] for i in range(4)))
    n = len(names)
    costs = {0: set(), 1: set()}
    for bits in product(range(2), repeat=4):
        w = sum(bits[i] for i in names)
        violation = w % 2  # right-hand side is zero
        edge = int(bits[0] != bits[2])
        assert violation == edge
        # Check the reduction's actual auxiliary-vertex costs independently.
        network = 0
        for i in range(1, n + 1, 2):  # odd i violate the parity equation
            network += min(
                sum(mult for name, mult in multiplicity.items() if bits[name] != side)
                + (i if side else n - i)
                for side in (0, 1)
            )
        assert network == sum(min(w + (n - i), n - w + i) for i in range(1, n + 1, 2))
        costs[violation].add(network)
    print("All 16 assignments: one edge costs exactly the violation bit.")
    for violation, options in costs.items():
        print("Actual reduction costs with violation bit", violation, sorted(options))
    assert max(costs[0]) > min(costs[1])


if __name__ == "__main__":
    main()
