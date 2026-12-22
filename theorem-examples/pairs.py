"""Finite neighborhood and probability checks for Note 216, Appendix A."""
from fractions import Fraction
from itertools import product

if not __debug__:
    raise SystemExit("Enable Python assertions.")


def step(v, i):
    return v[:-1] if v and v[-1] == i else v + (i,)


def neighbors(v):
    # Written root-first. This reverses the order of words in the Lean source.
    assert len(v) < 6, "The check only uses a radius-six neighborhood"
    return tuple(step(v, i) for i in range(3))


def check_pair(blue, u, v):
    def boundary(x):
        return sum(blue(w) != blue(x) for w in neighbors(x)) == 1

    def center(x):
        return all(blue(w) == blue(x) and boundary(w) for w in neighbors(x))

    def in_star(x):
        return any(center(w) for w in (x, *neighbors(x)))

    def in_cluster(x):
        return in_star(x) or (boundary(x) and any(
            blue(w) == blue(x) and boundary(w) for w in neighbors(x)))

    assert blue(u) and blue(v) and boundary(u) and boundary(v)
    assert v in neighbors(u)
    # Exactly the two rules for a blue pair.
    conflicts = [x for x in (u, v) for w in neighbors(x)
                 if not blue(w) and in_cluster(w)]
    paper_free = not conflicts
    lean_free = all(in_star(x) for x in conflicts)
    return paper_free, lean_free


def blue_path(x):
    return 2 not in x


assert check_pair(blue_path, (0,), ()) == (True, True)
assert check_pair(blue_path, (), (1,)) == (True, True)
print("Two overlapping pairs on a blue path are free under both rules.")

# Two blue stars. The central pair joins a leaf of each. A red pair
# (2,), (2,0) lies next to the blue root.
blue_vertices = {(), (0,), (1,), (0, 1), (2, 0, 1)}
for c in ((1,), (0, 1)):
    for branch in (0, 2):
        blue_vertices.update((c + (branch,), c + (branch, 1)))
assert check_pair(blue_vertices.__contains__, (), (0,)) == (False, True)
print("A blue pair joining two star leaves is excluded by the paper and free in Lean.")

# For the paper's auxiliary uniforms the four quarter-intervals give
# an exact grid analogue by translation. The continuous proof is in README.
# For the Lean rule use a Gaussian cutoff at 0, passing with probability 1/2.
def probabilities(test, labels):
    outcomes = [(test(a, b), test(b, c)) for a, b, c in product(labels, repeat=3)]
    return tuple(Fraction(sum(flag(x, y) for x, y in outcomes), len(outcomes))
                 for flag in (lambda x, y: x, lambda x, y: y, lambda x, y: x and y))


paper = probabilities(lambda a, b: (a+b) % 4 == 0, range(4))
lean = probabilities(lambda a, b: a and b, (False, True))
assert paper == (Fraction(1, 4), Fraction(1, 4), Fraction(1, 16))
assert lean == (Fraction(1, 4), Fraction(1, 4), Fraction(1, 8))
print("Illustrative matched marginal 1/4: modulo-sum joint 1/16, all-pass joint 1/8.")
