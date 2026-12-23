"""Two reversible walks with a one-half rest probability and identical support."""
from fractions import Fraction
from itertools import permutations

if not __debug__:
    raise SystemExit("Leave Python assertions enabled.")

def inverse(g):
    return tuple(g.index(i) for i in range(len(g)))

identity = (0, 1, 2, 3, 4)
g = (1, 0, 3, 4, 2)  # (01)(234)
c = (1, 2, 3, 4, 0)  # (01234)
moves = (identity, g, inverse(g), c, inverse(c))
# Every nonidentity move changes every point, so even the joint distribution
# of the set of fixed points agrees for the two laws.
assert all(all(g[i] != i for i in identity) for g in moves[1:])
generated = {identity}
todo = [identity]
while todo:
    h = todo.pop()
    for m in moves:
        p = tuple(h[m[i]] for i in range(5))
        if p not in generated:
            generated.add(p)
            todo.append(p)
assert generated == set(permutations(identity))
for label, weights, expected in [('A', [12,5,5,1,1], Fraction(145,72)),
                                 ('B', [12,3,3,3,3], Fraction(15,8))]:
    assert sum(weights) == 24 and weights[0] == 12
    m = [[sum(w for move, w in zip(moves,weights) if move[i] == j)
          for j in range(5)] for i in range(5)]
    assert m == list(map(list,zip(*m))) and all(m[i][i]==12 for i in range(5))
    for length in range(1, 6):
        for x in permutations(identity, length):
            fixed = sum(w for move, w in zip(moves, weights) if all(move[i] == i for i in x))
            assert fixed == 12
    score = Fraction(sum(a*a for row in m for a in row),24**2)
    assert score == expected
    print(label, 'weights out of 24', weights, 'expected fixed points 5/2',
          'score',score,'mixes one point',score<=2)
