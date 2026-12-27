"""Check the sharp four-bit obstruction for affine predictors over characteristic zero."""
from fractions import Fraction
from itertools import combinations

POINTS = range(1, 16)


def weight(x):
    return 3 if x.bit_count() in (1, 4) else 1


def solve(points):
    # Solve a.x=1 for each of four independent rows x, or discard a dependent set.
    rows = [[Fraction((x >> j) & 1) for j in range(4)] + [Fraction(1)]
            for x in points]
    for j in range(4):
        i = next((i for i in range(j, 4) if rows[i][j]), None)
        if i is None:
            return None
        rows[i], rows[j] = rows[j], rows[i]
        rows[j] = [z / rows[j][j] for z in rows[j]]
        for i in range(4):
            if i != j:
                rows[i] = [x - rows[i][j] * y for x, y in zip(rows[i], rows[j])]
    return tuple(row[-1] for row in rows)


def value(a, x):
    return sum(a[j] for j in range(4) if (x >> j) & 1)


def main():
    # A maximal set of simultaneous hits spans the whole space. Otherwise add
    # an independent cube point and solve the enlarged consistent system.
    systems = 0
    solutions = set()
    for basis in combinations(POINTS, 4):
        a = solve(basis)
        if a is not None:
            assert all(value(a, x) == 1 for x in basis)
            systems += 1
            solutions.add(a)
    scores = {a: sum(weight(x) for x in POINTS if value(a, x) == 1)
              for a in solutions}
    assert sum(map(weight, POINTS)) == 25 and max(scores.values()) == 12
    print(f"{systems} independent systems, {len(solutions)} coefficient vectors")
    print("Maximum weighted hits for a linear form: 12 of 25")
    # The remaining 13 parts are assigned to the constant one.
    errors = []
    for x in range(16):
        hits = sum(weight(s) for s in POINTS if (s & x).bit_count() == 1)
        assert hits == (12 if x else 0)
        errors.append(Fraction(25 - hits if x else 13, 38))
    assert set(errors) == {Fraction(13, 38)}
    print(f"All {len(errors)} inputs have affine error {errors[0]}")
    assert Fraction(161, 128)**3 < 2 and 5**3 < 2**7
    print("Both rounding inequalities hold. Cutoff:", Fraction(6*3300, 7))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    main()
