"""Note 215. Exhaustive checks on labelled graphs, using exact integer cut tests.

Run with Python 3.9+. Each parallel copy gets its own orientation bit.
"""
from itertools import combinations, product


def counts(n, edges, moduli):
    # One representative of each complementary pair of nontrivial cuts.
    cuts = []
    for mask in range(1, 1 << (n - 1)):
        side = tuple(v for v in range(n - 1) if mask >> v & 1)
        capacity = sum((u in side) != (v in side) for u, v in edges)
        if capacity == 0:
            return None
        cuts.append((side, capacity))
    result = {m: [0, 0, 0, 0] for m in moduli}
    for signs in product((-1, 1), repeat=len(edges)):
        imbalance = [0]*n
        for (u, v), s in zip(edges, signs):
            imbalance[u] += s
            imbalance[v] -= s
        # Worst ratio of absolute net flow across a cut (all weights one)
        # to its size. Compare fractions by cross multiplication.
        num, den = 0, 1
        for side, capacity in cuts:
            b = abs(sum(imbalance[v] for v in side))
            if b*den > num*capacity:
                num, den = b, capacity
        for m, row in result.items():
            balance = all(b % m == 0 for b in imbalance)
            row[0] += balance
            row[1] += balance and num < den
            # Gale-Hoffman with all weights between 1 and (m+1)/(m-1).
            # These orientations are counted separately from modulo balance.
            row[2] += m*num <= den
            row[3] += m*num < den
    for ordinary, strong, closed, strict in result.values():
        assert bool(ordinary) == bool(closed)
        assert bool(strong) == bool(strict)
    return result


def main():
    if not __debug__:
        raise RuntimeError("Use Python without -O to run the assertions.")
    moduli = (3, 5, 7)
    totals = {m: [0, 0] for m in moduli}
    graphs = orientations = 0
    for n in range(2, 5):
        pairs = list(combinations(range(n), 2))
        for multiplicities in product(range(3), repeat=len(pairs)):
            edges = [e for e, c in zip(pairs, multiplicities) for _ in range(c)]
            rows = counts(n, edges, moduli)
            if rows is None:
                continue
            graphs += 1
            orientations += 2**len(edges)
            for m, row in rows.items():
                totals[m][0] += bool(row[0])
                totals[m][1] += bool(row[1])
    assert graphs == 646
    print("Connected labelled loopless graphs on 2 to 4 vertices, multiplicities 0 to 2")
    print(f"{graphs} graphs, {orientations} orientations")
    for m, (ordinary, strong) in totals.items():
        print(f"m={m} graphs with a modulo orientation {ordinary}, with a strong one {strong}")
    print("Both flow comparisons agreed on existence for every graph and modulus.")
    edges = list(combinations(range(6), 2))
    ordinary, strong, closed, strict = counts(6, edges, (3,))[3]
    assert (ordinary, strong, closed, strict) == (80, 0, 2640, 0)
    print(f"K6, m=3, {2**len(edges)} orientations")
    print(f"Modulo orientations {ordinary}, strong modulo orientations {strong}")
    print(f"Orientations supporting positive circular flow at 3: {closed}, below 3: {strict}")


if __name__ == "__main__":
    main()
