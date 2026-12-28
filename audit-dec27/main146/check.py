"""Two controls for the odd-length step. Run python3 -I -B check.py."""
from itertools import product

if not __debug__:
    raise RuntimeError("run with assertions enabled")


def circuit(a, x, y, b, u, v):
    # One threshold gate and no bottom gates.
    return -a - 2*x + y - b + u + v >= -1


def control():
    rows = []
    for a, b in product((0, 1), repeat=2):
        original = same = corrected = naive = ties = 0
        for x, y, u, v in product((0, 1), repeat=4):
            score = -2*x + y + u + v
            t = -1 + a + b
            gate = circuit(a, x, y, b, u, v)
            assert gate == (score >= t)
            dot = (x*u + y*v) % 2
            original += gate == ((dot + a*b) % 2)
            same += gate == dot
            fixed = (-score >= 1-t) if a*b else (score >= t)
            assert fixed == (gate ^ (a*b))
            corrected += fixed == dot
            naive += ((-score >= -t) if a*b else (score >= t)) == dot
            ties += (score == t)
        assert corrected == original
        rows.append((original, same, corrected, naive, ties))
        print(f"{a}{b}: original={original} unchanged={same} corrected={corrected} "
              f"naive={naive} ties={ties} (out of 16)")
    assert [r[0] for r in rows] == [7, 8, 8, 10]
    assert rows[-1][1:4] == (6, 10, 6)
    total = sum(r[0] for r in rows)
    assert total == 33 and total*100 > 51*64
    assert all(r[0]*4 < total for r in rows[:-1])
    print("Full agreement 33/64. Only 11 preserves it and must be complemented.")


if __name__ == "__main__":
    control()
