"""Note 166. Exact Boolean relations and exhaustive two-state selector tests."""
from itertools import product


def compose(A, B):
    return frozenset((x, z) for x, y in A for u, z in B if y == u)


def word(letters, I, w):
    out = I
    for a in w:
        out = compose(out, letters[a])
    return out


def alphabet(h):
    I = frozenset((i, i) for i in range(h))
    P = frozenset((i, 1 - i if i < 2 else i) for i in range(h))
    R = frozenset((i, (i + 1) % h) for i in range(h))
    B = I - {(0, 0)}
    U = I | {(0, 1)}
    return I, dict(P=P, R=R, U=U, B=B)


for h in range(2, 13):
    I, four = alphabet(h)
    changed = dict(four)
    changed['T'] = compose(changed['P'], changed.pop('U'))
    assert len(set(four.values())) == len(set(changed.values())) == (3 if h == 2 else 4)
    assert not any(I < letter for letter in changed.values())
    assert word(changed, I, 'PT') == four['U']
    assert (1, 0) in changed['T'] and (1, 1) in changed['T']
    for i in range(h):
        # R^(-j) B R^j deletes just j, with the right action convention.
        t = ''.join('R' * ((-j) % h) + 'B' + 'R' * j for j in range(h) if i != j)
        assert t and word(changed, I, t) == {(i, i)}
print('h=2..12: the replacement alphabet omits every strict superset of I.')
print('P T restores U, and every nonempty selector product is E_ii.')


def exhaustive():
    # At h=2 the swap and rotation are identical, leaving P, U, B.
    # A relation on two states has two 2-bit rows and acts on four subsets.
    I, four = alphabet(2)
    layers = [four[a] for a in 'PUB']
    selectors = [(0, 2, 0), (2,)]
    assert [word(four, I, w) for w in ('PBP', 'B')] == [frozenset({(i, i)}) for i in range(2)]
    tests = [(t, True) for t in selectors]
    for i, left in enumerate(selectors):
        for j, right in enumerate(selectors):
            tests.append((left + right, i == j))
            for a, layer in enumerate(layers):
                tests.append((left + (a,) + right, (i, j) in layer))
    relations = list(product(range(4), repeat=2))
    survivors = set()
    for e0, e1 in relations:
        # On two vertices every silent connection has a path of length at most one.
        closure = (0, 1 | e0, 2 | e1, 3)
        tables = [(0, closure[u], closure[v], closure[u | v]) for u, v in relations]
        for letters in product(range(16), repeat=3):
            advance = [tables[a] for a in letters]
            for initial in range(4):
                # Bit f of possible records whether the subset f can be final.
                possible = 0b1111
                for w, wanted in tests:
                    reached = closure[initial]
                    for a in w:
                        reached = advance[a][reached]
                    accepts = (0, 0b1010, 0b1100, 0b1110)[reached]
                    possible &= accepts if wanted else ~accepts
                    if not possible:
                        break
                for final in range(4):
                    if possible >> final & 1:
                        survivors.add((e0, e1, letters, initial, final))

    def index(A, flip):
        return relations.index(tuple(sum(1 << (y ^ flip) for x, y in A if x == (i ^ flip))
                                     for i in range(2)))

    expected = {(e0, e1, tuple(index(A, flip) for A in layers), 3, 3)
                for e0, e1, flip in product([0, 1], [0, 2], [0, 1])}
    assert survivors == expected
    print(f'h=2: {len(tests)} tests on {16**4 * 4**2:,} machines with arbitrary silent moves.')
    print(f'{len(survivors)} pass: two renamings, each with four choices of silent self-loops.')
    print('Every survivor has both states initial and final. No single-start survivor.')


if __name__ == '__main__':
    exhaustive()

# The paper uses strict > 10, where the Lean induction only needs ≥ 10.
from fractions import Fraction
r = Fraction(41, 50)
assert 4 * r**7 < 1
total = sum(r**(i + j + 1) for i in range(5) for j in range(5))
assert total > 10
print(f'The 25-term sum at 41/50 exceeds 10 by {total - 10}.')
