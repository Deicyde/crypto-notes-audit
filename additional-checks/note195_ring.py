"""A further cover in note 195 that is not regular over the original grid.

Python 3 standard library. The check uses the free basis and winding values
in Lueck/Statements.lean:93–97,139–147. It checks the covering data and
the arithmetic of the advertised bound, not the nullity of the matrix.
"""
from collections import Counter, deque
from fractions import Fraction
from itertools import product


def check(n):
    assert n >= 2
    # Identify the field set with 0..63, preserving 0. No field arithmetic
    # enters the generator assignments. Edges at a=0 or b=0 form a tree.
    A = set(range(1, 33))
    sheets = set(product(range(n), range(2)))
    start = (0, 0)

    def shift(x):
        i, b = x
        return ((i + 1) % n, b)

    def flip(x):
        i, b = x
        return (i, b ^ int(i == 1))

    def identity(x):
        return x

    images = {(a, b): shift if a in A and b in A else
              flip if (a, b) == (33, 33) else identity
              for a, b in product(range(1, 64), repeat=2)}
    assert len(images) == 3969
    moves = set(images.values())
    assert moves == {shift, flip, identity}
    # Each generator is a permutation and the projection to i intertwines
    # it with the corresponding translation on the ring. Checking the
    # three distinct permutations suffices for all 3969 generators.
    turns = {shift: 1, flip: 0, identity: 0}
    for (a, b), move in images.items():
        assert turns[move] == int(a in A and b in A)
    for move in moves:
        assert {move(x) for x in sheets} == sheets
        assert all(move(x)[0] == (x[0] + turns[move]) % n for x in sheets)
    assert Counter(i for i, b in sheets) == {i: 2 for i in range(n)}

    # A transitive action gives a connected cover. The stabilizer N of
    # start lies in K = ker(turns), with [H:N]=2n, [H:K]=n, [K:N]=2.
    orbit = {start}
    pending = deque([start])
    while pending:
        x = pending.popleft()
        for move in moves:
            y = move(x)
            if y not in orbit:
                orbit.add(y)
                pending.append(y)
    assert orbit == sheets
    # flip belongs to N, but shift^{-1} flip shift does not (left action).
    assert flip(start) == start
    undo = {shift(x): x for x in sheets}
    assert undo[flip(shift(start))] == (0, 1)
    bound = Fraction(1024, n)
    assert bound * len(sheets) == 2048
    print(f"n={n}: connected {len(orbit)}-sheet cover, two sheets over each "
          f"ring sheet, nonnormal stabilizer. Stated bound per sheet: {bound}.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are active.")
    for size in (2, 3, 2048):
        check(size)
