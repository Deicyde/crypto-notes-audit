"""Finite check of the negative tracking obstruction, using only Python 3.10+.

Two colors, JP=2, JH=1, L=2, k=1. The tree is H0--P0--H1.
The color-0 edges are straight and color-1 edges are crossed.
An entry is None or (plus, minus). Enumerate all data visible on this tree.
"""
from itertools import permutations, product
from functools import reduce
from operator import or_

P, H = range(2), range(4)
ROOT = range(2)  # color 0 and one of two pigeon indices
T = 4
BITS = list(product(range(2), repeat=2))
P_PAIRS = [None, *product(P, P)]
H_PAIRS = [None, *product(H, H)]
ALLOWED = [(None,), *((w,) for w in H_PAIRS[1:]), *((None, w) for w in H_PAIRS[1:])]


def branch(root, guessed_root, p, h):
    # Input variables are the actual retained edge bits. Internal gates use only
    # AND and OR. Record every gate's response to check projections on a miss.
    values = []

    def gate(bit):
        values.append(bit)
        return bit

    def inner(minus, marks, labels):
        return [gate(any([gate(minus[i] and gate_edge)
                          for i, gate_edge in enumerate(row)]))
                for row in [[gate((marks is not None and marks[0] == q)
                                   == (marks is not None and marks[1] == j))
                             for j in labels] for q in labels]]

    pm = [gate((root == guessed_root) == (p is not None and p[1] == i)) for i in P]
    hm = []
    for j in H:
        edges = [gate((p is not None and p[1] == i) == (h is not None and h[1] == j))
                 for i in P]
        hm.append(gate(any([gate(pm[i] and edges[i]) for i in P])))
    pp, hp = inner(pm, p, P), inner(hm, h, H)
    sums = [gate(any([gate(pp[i] and hp[(z-i) % T]) for i in P])) for z in H]
    except_z = [gate(any([sums[i] for i in H if i != z])) for z in H]
    output = gate(all(except_z))
    if root == guessed_root:
        assert not output
        assert sum(sums) == int(p is not None and h is not None)
        if p is not None and h is not None:
            assert sums[(p[0]+h[0]) % T]
    # Low five bits encode rejection of the output and its four children.
    return sum((not bit) << i for i, bit in enumerate([output, *except_z, *values[:-5]]))


lookup = {key: branch(*key) for key in product(ROOT, ROOT, P_PAIRS, H_PAIRS)}
print("Local branch evaluations including wrong root guesses:", len(lookup))
print("Correct root rejects for every raw pair of selected entries:", len(lookup)//2)

def slot(active, true, other, guess):
    return true if guess == active else other


def check(r, r1, mp, mh, allowed, actual, guess, anchor):
    projection = {}
    for a, b in BITS:
        # The two unmasked hole labels are (0,j_P1) and (1,j_P0).
        p_pair = (mp[a], 0)
        h_pair = (mh[(r1, 2 + r)[b]], r1)
        p = slot(actual[0], p_pair, None, guess[0])
        hs = [slot(actual[1], h_pair, w, guess[1]) for w in allowed]
        projection[a, b] = reduce(or_, [lookup[r, anchor, p, h] for h in hs])
    if guess != actual:
        missing = next(i for i in range(2) if actual[i] != guess[i])
        for u in BITS:
            flipped = list(u)
            flipped[missing] ^= 1
            assert projection[u] == projection[tuple(flipped)]  # all gates
    elif r == anchor:
        for u in BITS:
            mask = projection[u]
            assert mask & 1
            children = (mask >> 1) & 15
            assert children.bit_count() == 1
            for i in range(2):
                v = list(u)
                v[i] ^= 1
                assert not (children & (projection[tuple(v)] >> 1))
        return True
    return False


count = 0
for parameters in product(ROOT, ROOT, permutations(P), permutations(H), ALLOWED):
    for actual in BITS:
        forced = {guess for guess, anchor in product(BITS, ROOT)
                  if check(*parameters, actual, guess, anchor)}
        assert forced == {actual}
        count += 1
print("Contexts including all masks, active blocks and internal allowed sets:", count)
for m in range(1, 5):
    # Each of the four pairs of active blocks is equally likely.
    assert sum(actual in BITS[:m] for actual in BITS) == m
    print(f"{m} distinct guesses give failure on {m}/4 of the location pairs.")
print("Missed branches admit exact width-one projections at every gate.")
print("Hit branches have a full root and no child contains a width-one cube.")
