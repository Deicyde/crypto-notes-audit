"""Exact finite checks for the two readings of pair mixing in note 185.

An equation is a tuple of variable indices together with a parity bit.
The two positions sampled from an equation must differ. Variable indices
in those positions can coincide, as permitted by Definition 7.1.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product
from math import comb


def average(values):
    values = list(values)
    return sum(values, Q(0)) / len(values)


def signs(x):
    return [(-1) ** b for b in x]


def separated(equation, x):
    row, _ = equation
    ones = sum(x[i] for i in row)
    return ones * (len(row) - ones)


def pair_count(equation):
    return comb(len(equation[0]), 2)


def violation(equation, x):
    row, rhs = equation
    return (sum(x[i] for i in row) + rhs) % 2


def centered_sum(equation, x):
    """The summand in Equations.lean, PairsMix."""
    row, _ = equation
    mu = average(signs(x))
    return sum(((-1) ** (x[row[i]] + x[row[j]]) - mu**2)
               for i in range(len(row)) for j in range(i + 1, len(row)))


def equation_first(equations, x):
    return average(Q(separated(e, x), pair_count(e)) for e in equations)


def pair_first(equations, x):
    return Q(sum(separated(e, x) for e in equations), sum(map(pair_count, equations)))


def uniform_pair_example():
    # Symmetrize over positions. Count each equation with both right-hand
    # sides to keep the violation rate fixed for every assignment.
    rows = [(i, i) for i in range(4)]
    rows += [(i, j) for i, j in product(range(4), repeat=2) if i // 2 != j // 2] * 2
    for row in [(0, 0, 1, 1), (2, 2, 3, 3)]:
        rows.extend(sorted(set(permutations(row))))
    assert len(rows) == 32
    equations = [(row, bit) for row in rows for bit in (0, 1)]

    # Stronger than the balanced-assignment test: the ordered pair of
    # variable labels is exactly uniform, even with i < j for the positions.
    law = Counter()
    for e in equations:
        row, _ = e
        weight = Q(1, len(equations) * pair_count(e))
        for i in range(len(row)):
            for j in range(i + 1, len(row)):
                law[row[i], row[j]] += weight
    assert law == {(i, j): Q(1, 16) for i, j in product(range(4), repeat=2)}
    for arity in (2, 4):
        selected = [row for row in rows if len(row) == arity]
        for i in range(arity):
            assert Counter(row[i] for row in selected) == {u: len(selected) // 4 for u in range(4)}
    for x in product((0, 1), repeat=4):
        assert average(violation(e, x) for e in equations) == Q(1, 2)
        if sum(x) == 2:
            assert equation_first(equations, x) == Q(1, 2)

    a, b = (0, 0, 1, 1), (0, 1, 0, 1)
    counts = [average(separated(e, x) for e in equations) for x in (a, b)]
    assert counts == [Q(1, 2), Q(7, 4)]
    assert [average(centered_sum(e, x) for e in equations) for x in (a, b)] == [Q(15, 8), -Q(5, 8)]
    change = (counts[1] - counts[0]) / 2
    assert change == Q(5, 8)
    print("Equation first: all 16 ordered label pairs have mass 1/16.")
    print(f"Mean separated pairs for 0011 vs 0101: {counts[0]} vs {counts[1]}.")
    print(f"Change in the cost per equation: {change}, with both violation rates 1/2.")


def aggregate_example():
    rows = [(0, 0), (1, 1), (0, 0, 1, 1)]
    for rhs in (0, 1):
        equations = [(row, rhs) for row in rows]
        for x in product((0, 1), repeat=2):
            assert average(centered_sum(e, x) for e in equations) == 0
            assert average(violation(e, x) for e in equations) == rhs
            if sum(x) == 1:
                assert equation_first(equations, x) == Q(2, 9)
                assert pair_first(equations, x) == Q(1, 2)
    print("PairsMix error 0 for all four assignments on two variables.")
    print("Balanced separation: equation first 2/9, pair first 1/2.")


def close_arities(k):
    """A compressed finite distribution with arities k and k-2.

    Label 0 or 1 belongs to the first group, 2 or 3 to the second.
    The first two entries of a long row are uniform among the eight
    same-group ordered pairs. A short row uses the eight cross-group
    pairs. The other positions are independent uniform labels. Thus
    every pair of positions except (0,1) has joint mass 1/16 per label
    pair. Each row uses a fair, independent right-hand side.
    """
    assert k >= 4 and k % 2 == 0
    long, short = comb(k, 2), comb(k - 2, 2)
    labels = list(product(range(4), repeat=2))
    types = [(long, True), (short, False)]
    def distribution(same):
        return {(i, j): Q(int((i // 2 == j // 2) == same), 8) for i, j in labels}
    def pair_law(count, same):
        special = distribution(same)
        return {ij: (special[ij] + Q(count - 1, 16)) / count for ij in labels}
    def gap(weights):
        # Difference of expected gadget costs on the two assignments.
        # The constant term cancels for each row and the fair RHS keeps
        # both violation rates equal. Only half the pair difference remains.
        def separated_total(x):
            return sum(weight * count * sum(mass for (i, j), mass in
                       pair_law(count, same).items() if x[i] != x[j])
                       for (count, same), weight in zip(types, weights))
        return (separated_total((0, 1, 0, 1)) - separated_total((0, 0, 1, 1))) / 2
    def sample(weights):
        return {ij: sum(weight * pair_law(count, same)[ij] for
                       (count, same), weight in zip(types, weights)) for ij in labels}
    def centered(weights, x):
        mu = average(signs(x))
        return sum(weight * count * sum(mass * ((-1)**(x[i]+x[j]) - mu**2)
                   for (i, j), mass in pair_law(count, same).items())
                   for (count, same), weight in zip(types, weights))

    # Exact equation-first uniformity at two almost equal lengths.
    weights = [Q(long, long + short), Q(short, long + short)]
    assert set(sample(weights).values()) == {Q(1, 16)}
    cost = gap(weights)
    assert cost == Q(long - short, 4 * (long + short)) > 0
    # Conversely, equal mass on each arity makes the two special-pair
    # biases cancel in the sum, not in the sampled pair probability.
    equal = [Q(1, 2), Q(1, 2)]
    assert all(centered(equal, x) == 0 for x in product(range(2), repeat=4))
    assert gap(equal) == 0
    law = sample(equal)
    delta = sum(mass for (i, j), mass in law.items() if i // 2 != j // 2) - Q(1, 2)
    assert delta == Q(1, 4 * short) - Q(1, 4 * long) > 0
    print(f"Lengths {k} and {k-2}: uniform equation-first pairs, cost change {cost}.")
    print(f"Equal length weights: formal error 0, equation-first separation exceeds 1/2 by {delta}.")


def same_length_distribution():
    """Use exactly the paper's row lengths and weights, with synthetic labels.

    Write a label as 2*group + bit. Low bits are independent and fair.
    For length 510 permute 255 group zeros and 255 ones uniformly.
    For length 1020 use independent uniform groups.
    For length 5610 use a common fair group with probability p and
    independent fair groups otherwise. All right-hand sides are fair.
    Pairs within a length are exchangeable, so we need only two positions.
    """
    weights = {510: Q(121, 512), 1020: Q(390, 512), 5610: Q(1, 512)}
    counts = {n: comb(n, 2) for n in weights}
    assert sum(weights.values()) == 1
    labels = list(product(range(4), repeat=2))

    def test(p):
        assert 0 < p < 1
        by_length = {}
        for n in weights:
            # Directly count probabilities of two group labels. Division
            # by four accounts for the two independent low bits.
            law = {}
            for i, j in labels:
                equal = i // 2 == j // 2
                if n == 510:
                    mass = Q(1, 2) * Q(255 - int(equal), 509)
                elif n == 1020:
                    mass = Q(1, 4)
                else:
                    mass = (1 - p) / 4 + p * Q(int(equal), 2)
                law[i, j] = mass / 4
            assert all(sum(law[i, j] for j in range(4)) == Q(1, 4) for i in range(4))
            by_length[n] = law
        sampled = {ij: sum(weights[n] * by_length[n][ij] for n in weights) for ij in labels}
        total = {ij: sum(weights[n] * counts[n] * by_length[n][ij] for n in weights) for ij in labels}
        assert sum(sampled.values()) == 1
        def sep(law, x):
            return sum(law[i, j] for i, j in labels if x[i] != x[j])
        def error(x):
            mu = average(signs(x))
            return sum(total[i, j] * ((-1)**(x[i] + x[j]) - mu**2) for i, j in labels)
        a, b = (0, 0, 1, 1), (0, 1, 0, 1)
        gap = (sep(total, b) - sep(total, a)) / 2
        worst = max(abs(error(x)) for x in product(range(2), repeat=4))
        return sampled, gap, worst, sep(sampled, a) - Q(1, 2)

    p = Q(121, 509)
    sampled, gap, worst, extra = test(p)
    assert set(sampled.values()) == {Q(1, 16)} and extra == 0
    assert gap == p * (counts[5610] - counts[510]) / 2048 > 1800
    assert worst == 4 * gap
    print(f"Paper length weights, p={p}: every ordered label pair has mass 1/16. "
          f"Cost gap {gap} per equation.")
    p *= Q(counts[510], counts[5610])
    sampled, gap, worst, extra = test(p)
    assert gap == worst == 0 and extra > 0
    print(f"Paper length weights, p={p}: formal error 0 for all 16 assignments. "
          f"Equation-first separation for 0011 exceeds 1/2 by {extra}.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are active.")
    uniform_pair_example()
    aggregate_example()
    close_arities(5610)
    same_length_distribution()
