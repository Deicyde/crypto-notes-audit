"""Construct ordinary proofs and verify both restrictions by exact finite tests."""
from itertools import combinations, permutations
from math import comb, factorial


def build(q, N):
    assert 2 <= q < N and N % q
    blocks = [sum(1 << j for j in seq) for seq in combinations(range(N), q)]
    rows = {1 << j: frozenset(b for b in blocks if b >> j & 1) for j in range(N)}
    conflicts = {frozenset([-b, -c]) for b, c in combinations(blocks, 2) if b & c}
    inputs = set(rows.values()) | conflicts
    assert all(len(clause) >= 2 for clause in inputs)
    assert all(any(-b in clause for clause in conflicts) for b in blocks)
    # Every weakening in this proof adds a positive literal.
    known = set(inputs)
    def weaken(C, D):
        assert C in known and C <= D and all(t > 0 for t in D - C)
        known.add(D)
        return D
    def resolve(C, D, b):
        assert C in known and D in known and b in C and -b in D
        E = (C - {b}) | (D - {-b})
        known.add(E)
        return E
    crossing = {}
    for S in range(1, 1 << N):
        if S.bit_count() % q == 0:
            continue
        z = S & -S
        goal = frozenset(b for b in blocks if b & S and b & ~S)
        line = rows[z]
        for b in sorted(rows[z] - goal):
            assert b & S == b
            tail = crossing[S ^ b]
            for c in sorted(tail - goal):
                assert c != b and c & b
                tail = resolve(tail, frozenset([-c, -b]), c)
            # If the tail already suffices, weakening by -b is legal using
            # the same collision witness. Here a crossing block always exists.
            assert -b in tail
            line = resolve(line, weaken(tail, goal | {-b}), b)
        crossing[S] = weaken(line, goal)
    assert not crossing[(1 << N)-1]
    return inputs, known, len(crossing)


def check(q, N):
    inputs, lines, count = build(q, N)
    n, a = divmod(N, q)
    m = n+a
    def label(i, j):
        return (1 << i) | (((1 << (q-1)) - 1) << (m+j*(q-1)))
    cell = {label(i, j): (i, j) for i in range(m) for j in range(n)}
    def restrict(C):
        if any(x < 0 and -x not in cell for x in C):
            return None
        return frozenset(x for x in C if abs(x) in cell)
    board = [frozenset(label(i, j) for j in range(n)) for i in range(m)]
    board += [frozenset(label(i, j) for i in range(m)) for j in range(n)]
    collisions = {frozenset([-x, -y]) for group in board for x, y in combinations(group, 2)}
    assert {restrict(C) for C in inputs} - {None} == set(board) | collisions
    live = {restrict(C) for C in lines} - {None}
    r = (n+1)//2
    u = max(1, r//2)
    def busy(C):
        return sum(any(-x in C for x in B) or len(B & C) >= u for B in board)
    heavy = [C for C in live if busy(C) >= u]
    cases = 0
    for I in combinations(range(m), n-r):
        for J in permutations(range(n), n-r):
            yes = {label(i, j) for i, j in zip(I, J)}
            fixed = {x for x, (i, j) in cell.items() if i in I or j in J}
            true = yes | {-x for x in fixed - yes}
            assert any(not (C & true) and busy({x for x in C if abs(x) not in fixed}) >= u for C in heavy)
            cases += 1
    assert cases == comb(m, n-r)*comb(n, n-r)*factorial(n-r)
    print(f'q={q} N={N} subsets={count} inputs={len(inputs)} distinct-lines={len(lines)} '
          f'board={m}x{n} restricted-lines={len(live)} partial-matchings={cases}')


for q, N in [(2, 5), (2, 7), (2, 9), (2, 11), (3, 7), (3, 8), (3, 10), (4, 9), (6, 8)]:
    check(q, N)
