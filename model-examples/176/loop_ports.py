"""Replay the two selected equations at the origin of the graph in note 176.

Run with Python 3.10+ and pass the pinned crypto-notes checkout as argument.
The one-bit address census is illustrative. The witness uses only two
addresses, which exist for every positive address length.
"""
from collections import Counter
from itertools import product
from pathlib import Path
import subprocess
import sys


def check_source(path):
    pin = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
    assert subprocess.check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True).strip() == pin
    root = path / "notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver"
    shared = path / "notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Algebra/Graphs"
    statements = {
        shared / "Margulis.lean": ["![shear 0, shear 1, shear' 0, shear' 1]"],
        shared / "MultigraphDefs.lean": ["{e | G.tail e ∈ S ↔ G.head e ∉ S}"],
        root / "Definitions/Circuits.lean": [
            "address : G.cut {vertex} → Address t", "∑ e, y e.1 (q.address e) = q.value"],
        root / "Explicit/Expander.lean": [
            "abbrev Port := Fin 4 × Bool", "if j.2 = false then u",
            "else if j.1 = 0 then (u.1 - (u.2 + u.2), u.2)",
            "else if j.1 = 1 then (u.1 - (u.2 + u.2 + 1), u.2)",
            "else if j.1 = 2 then (u.1, u.2 - (u.1 + u.1))",
            "else (u.1, u.2 - (u.1 + u.1 + 1))"],
        root / "Explicit/Function.lean": [
            "Port → Address t", "∑ j, y (edgeAt q.1 j) (q.2.1 j) = q.2.2",
            "¬∃ y, ∀ i, x i = true → (equation i).Holds y",
            "fun j => address (edgeAt q.vertex j)", "(onto m fits).exists.1 q.exists_portEquation"],
    }
    for f, fragments in statements.items():
        text = f.read_text()
        for fragment in fragments:
            assert fragment in text, (f.name, fragment)


def origin(side):
    # Each edge is identified by its shear and its tail. For the incoming
    # port, evaluate the corresponding inverse shear at the origin.
    tails = [(0, 0), (side - 1, 0), (0, 0), (0, side - 1)]
    return [(i, tails[i] if incoming else (0, 0))
            for i, incoming in product(range(4), range(2))]


def test(side):
    ports = origin(side)
    counts = Counter(ports)
    assert [j for j, edge in enumerate(ports) if counts[edge] == 2] == [0, 1, 4, 5]
    # Both equations use address 0 on the four crossing edges. The second
    # one changes the incoming address at shear 0. The targets are 0 and 1.
    first = [(e, 0) for e in ports]
    second = [(e, int(j == 1)) for j, e in enumerate(ports)]
    cut = [(e, 0) for e in ports if counts[e] == 1]
    cells = sorted(set(first + second))
    assert len(cut) == 4 and len(cells) == 7
    solutions = [0, 0, 0]
    for bits in product(range(2), repeat=len(cells)):
        y = dict(zip(cells, bits))
        def parity(indices):
            return sum(y[v] for v in indices) % 2
        assert parity(first) == parity(cut)
        solutions[0] += (parity(cut), parity(cut)) == (0, 1)
        solutions[1] += (parity(first), parity(first)) == (0, 1)
        solutions[2] += (parity(first), parity(second)) == (0, 1)
    assert solutions == [0, 0, 32]
    print(f"side {side}: on 128 assignments to the 7 relevant cells, "
          f"cut solutions {solutions[0]}, same-address port solutions {solutions[1]}, changed-address port solutions {solutions[2]}")

    def support(addresses):
        return frozenset(cell for cell, n in Counter(zip(ports, addresses)).items() if n % 2)
    # Count equations that actually depend on some loop entry, not just
    # assignments to the ports. The equation's right side has two choices.
    rows = [support(a) for a in product(range(2), repeat=8)]
    sensitive = sum(any(counts[e] == 2 for e, _ in r) for r in rows)
    assert len(rows) == 256 and sensitive == 192 and len(set(rows)) == 64
    print(f"side {side}, t=1: {2*sensitive} of {2*len(rows)} origin equations depend on loops.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    check_source(Path(sys.argv[1]).resolve())
    for size in [2, 3, 17]:
        test(size)
