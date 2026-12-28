"""Recover an exact reachable game via position queries at affine bases."""
from collections import defaultdict
from functools import lru_cache


def pack(xs):
    return sum(v << i for i, v in enumerate(xs))


def unpack(x, width):
    return tuple((x >> i) & 1 for i in range(width))


def mix(a, b, c):
    assert len(a) == len(b) == len(c)
    return tuple(x ^ y ^ z for x, y, z in zip(a, b, c))


def rows(samples):
    """Lift x to (1,x). Keep the original representatives as well as pivots."""
    table = {}
    basis = []
    for x, y in samples:
        z = 2*pack(x)+1
        while z:
            p = z.bit_length()
            if p not in table:
                table[p] = z, y
                basis.append(x)
                break
            a, b = table[p]
            z ^= a
            y ^= b
        if not z:
            assert y == 0
    return basis, table


def basis(xs):
    assert len(set(map(len, xs))) == 1
    return rows((x, 0) for x in xs)[0]


def interpolate(samples):
    pairs = list(samples)
    upper = len(pairs[0][1])
    assert all(len(y) == upper for _, y in pairs)
    _, table = rows((x, pack(y)) for x, y in pairs)
    def predict(x):
        z, v = 2*pack(x)+1, 0
        while z:
            p, b = table[z.bit_length()]
            z ^= p
            v ^= b
        return unpack(v, upper)
    return predict


def learn(root, oracle):
    """Only the root and query function are supplied. No formula or dimension."""
    pending, learned, calls = {root[0]: [root[1]]}, {}, set()
    def ask(p):
        assert p not in calls
        calls.add(p)
        return oracle(p)
    while pending:
        k = min(pending)
        U = basis(pending.pop(k))
        before = {w: ask((k, w, None)) for w in U}
        first = before[U[0]]
        if isinstance(first, int):
            assert all(t == first for t in before.values())
            learned[k] = first
            continue
        answers = interpolate((x, tuple(t[2] for t in moves)) for x, moves in before.items())
        B = basis([(t[2],)+t[1] for moves in before.values() for t in moves])
        where = defaultdict(list)
        after = {}
        for b in B:
            after[b] = ask((k, b[1:], b[0]))
            where[tuple(t[0] for t in after[b])].append(b)
        keys = list(where)
        assert 1 <= len(keys) <= 2
        color = interpolate((x, (i,)) for i, key in enumerate(keys) for x in where[key])
        parts = []
        for index, key in enumerate(keys):
            X = list(where[key])
            if len(keys) == 2:
                other = where[keys[1-index]]
                for y in other[1:]:
                    t = mix(X[0], other[0], y)
                    after[t] = ask((k, t[1:], t[0]))
                    assert tuple(u[0] for u in after[t]) == key
                    X.append(t)
                assert len(X) == len(B)-1 and len(X) == len(basis(X))
            edges = []
            for i, dest in enumerate(key):
                assert k < dest
                pending.setdefault(dest, []).extend(after[b][i][1] for b in X)
                values = interpolate((b, after[b][i][1]) for b in X)
                edges.append((dest, values))
            parts.append(edges)
        learned[k] = answers, color, parts
        assert len(after) <= 2*(1+len(U[0]))

    def node(p):
        k, w, bit = p
        if isinstance(learned[k], int):
            return learned[k]
        answers, color, parts = learned[k]
        if bit is None:
            return tuple((k, w, a) for a in answers(w))
        b = (bit,)+w
        return tuple((dest, values(b), None) for dest, values in parts[color(b)[0]])
    return node, calls


def winner_fixture(n):
    """Direct position oracle of the cited family on x=u=0, in Lean list order.
    Only positions reached by this reconstruction are needed."""
    en = 6+5*n
    ax = en+1
    bt = ax+4*n
    tail = bt+1
    def oracle(p):
        k, w, i = p
        def move(free, pair):
            if i is None:
                return tuple((k, w, r if free else 0) for r in (0, 1))
            assert free or i == 0
            return tuple(pair(i, j) for j in (0, 1))
        if k in (0, 1):
            assert w == (0,)*k
            return move(False, lambda a, b: (1 if k == 0 else 6, w+(0,), None))
        if 6 <= k < en:
            r, part = divmod(k-6, 5)
            assert w[:2] == (0, 0)
            h = w[:r+2]
            if part == 0:
                assert w == h
                return move(False, lambda a, b: (k+1+b, h+(0,), None))
            if part <= 2:
                assert w == h+(0,)
                z = part-1
                return move(True, lambda a, b: (6+5*(r+1), h+(a,), None) if a == z else
                            (k+2, w+(a,), None))
            z = part-3
            assert w == h+(0, 1-z)
            return move(True, lambda a, b: (ax+4*r+2*z+a, (0, 1-z, a), None))
        if k == en:
            assert len(w) == n+2 and w[:2] == (0, 0)
            return move(False, lambda a, b: (bt if b else tail, (0, 0), None))
        if ax <= k < bt:
            z, bit = divmod((k-ax) % 4, 2)
            assert w == (0, 1-z, bit) and i is None
            return 0
        if k == bt:
            assert w == (0, 0) and i is None
            return 1
        assert tail <= k <= tail+2*n
        r, final = divmod(k-tail, 2)
        assert w == (0,)*(2+r+final)
        if final or r == n:
            assert i is None
            return 1
        return move(False, lambda a, b: (k+1+b, w+(0,), None))
    return oracle


def check(n):
    oracle = winner_fixture(n)
    root = (0, (), None)
    fitted, calls = learn(root, oracle)
    assert len(calls) == 7*n*n+16*n+8
    assert len(calls) <= 3*(7*n*n+85*n+50)//2
    en = 6+5*n
    targets = sum(k == en and bit is None for k, w, bit in calls)
    assert targets == n+1
    if n <= 12:
        @lru_cache(None)
        def play(p):
            value = fitted(p)
            # Post-check against the fixture, invisible to learn().
            assert value == oracle(p)
            if isinstance(value, int):
                return value
            outcomes = [play(v) for v in value]
            return (max if p[2] is None else min)(outcomes)
        assert play(root) == 1
        reached = play.cache_info().currsize
        play.cache_clear()
    else:
        reached = 'omitted'
    print(f'n={n} distinct-queries={len(calls)} E_n-queries={targets} '
          f'E_n-entries={2**n} positions-postchecked={reached}')


for n in (1, 2, 3, 4, 7, 10, 11, 12, 20, 32):
    check(n)
