"""Direct checks on the two interfaces, using only Python's standard library."""
from fractions import Fraction as Fr
from itertools import combinations, product


def field(p, n):
    """Table arithmetic from a monic polynomial whose X cycles through all nonzeros."""
    size = p**n
    # Trial reduction of X^n as a base-p vector with nonzero constant term.
    def add(a, b):
        if p == 2:
            return a ^ b
        acc, place = 0, 1
        while a or b:
            acc += ((a+b) % p) * place
            a, b, place = a//p, b//p, place*p
        return acc

    for reduction in range(1, size):
        if reduction % p == 0:
            continue
        multiples = [0]
        for _ in range(p-1):
            multiples.append(add(multiples[-1], reduction))
        logs, powers = [-1]*size, []
        x = 1
        while x and logs[x] == -1:
            logs[x] = len(powers)
            powers.append(x)
            high, low = divmod(p*x, size)
            x = add(low, multiples[high])
        if x == 1 and len(powers) == size-1:
            break
    else:
        raise ValueError("no primitive polynomial found")

    def mul(a, b):
        return powers[(logs[a]+logs[b]) % (size-1)] if a and b else 0

    def power(a, k):
        assert a or k > 0
        return powers[logs[a]*k % (size-1)] if a else 0

    return add, mul, power, powers


def check(p, e, m, through):
    h, q, M = p**e, p**(2*e), p**(e*m)
    size = M*M
    add, mul, power, powers = field(p, 2*e*m)
    z = powers[(size-1)//(M-1) % (size-1)]
    neg1 = p-1
    invz = power(z, -1)

    def sub(a, b):
        return add(a, mul(neg1, b))

    def fixed(k):
        return {x for x in range(size) if power(x, k) == x}

    F, E, D = fixed(q), fixed(M), fixed(h)
    assert len(F) == q and len(E) == M and len(D) == h and E & F == D
    assert z in E and len({power(z, q**i) for i in range(m)}) == m
    assert power(z, q**m) == z

    # All translates, including the empty pattern, tested by polynomial evaluation.
    masks = {tuple(0 for t in sorted(F))}
    for s in F:
        row = []
        for t in sorted(F):
            x = sub(t, s)
            b = sub(power(x, h), x)
            row.append(add(1, power(b, h-1)))
            assert row[-1] == int(x in D)
        masks.add(tuple(row))
    assert len(masks) == h+1
    proj = {x: int(x in E) for x in range(size)}
    proj[None] = 1

    def recip(x):
        return mul(z, power(x, -1)) if x else None

    def projective_rows(word, y):
        return (tuple(word[add(y, t)] for t in sorted(F)),
                tuple(word[recip(add(y, power(t, h)))] for t in sorted(F)))

    for y in range(size):
        for row in projective_rows(proj, y):
            assert row in masks
    assert sum(proj.values()) == M+1
    print(f"h={h} m={m} |K|={size} z={z}  projective weight={M+1}/{size+1}, rows={2*size}")
    if m == 1 and h == 3:
        # Base-field projective minimum at k=7, using every triple on the norm circle.
        circle = sorted(x for x in F if power(x, h+1) == 1)
        assert len(circle) == h+1
        def evaluate(x, S):
            acc = 1
            for a in F.difference(S):
                acc = mul(acc, sub(x, a))
            return acc
        for S in combinations(circle, 3):
            word = {x: evaluate(x, S) for x in F}
            word[None] = 0
            assert sum(bool(v) for v in word.values()) == 3
            for y in F:
                r0, r1 = projective_rows(word, y)
                assert r0 == tuple(evaluate(add(y, t), S) for t in sorted(F))
                assert r1 == tuple(evaluate(mul(add(power(y, h), t),
                                                  power(invz, h)), S) for t in sorted(F))
        # No complete quadrangle in PG(2,9) can have collinear diagonal points.
        assert add(1, 1) != 0
        print("  projective norm triples=4, tested at each of 9 translations on both sides")
    if not through:
        return
    params = {0: {t: mul(power(t, h), invz) for t in F}, 1: {t: t for t in F}}
    assert all(len(set(ts.values())) == q for ts in params.values())

    def step(g, i, x):
        a, b, c, d = g
        if i == 0:
            return a, add(b, mul(a, x)), c, add(d, mul(c, x))
        return add(a, mul(b, x)), b, add(c, mul(d, x)), d

    def subgroup():
        for a, b, c in product(E, repeat=3):
            rhs = add(1, mul(b, c))
            if a:
                yield a, b, c, mul(rhs, power(a, -1))
            elif not rhs:
                for d in E:
                    yield a, b, c, d

    J = set(subgroup())
    assert len(J) == M*(M*M-1)
    assert all(sub(mul(a, d), mul(b, c)) == 1 for a, b, c, d in J)
    for x, y in product(params[0].values(), params[1].values()):
        # U(x)L(-y) belongs to J exactly when both individual steps do.
        matrix = (sub(1, mul(x, y)), x, sub(0, y), 1)
        assert (matrix in J) == (x in E and y in E)
    for g in J:
        lines = []
        for i in range(2):
            line = {t: step(g, i, params[i][t]) for t in F}
            assert len(set(line.values())) == q
            assert {t for t in F if line[t] in J} == D
            lines.append(set(line.values()))
        assert lines[0] & lines[1] == {g}
    print(f"  regular weight={len(J)}/{size*(size*size-1)}, subgroup-based rows={2*len(J)}")

    vertex_fraction = Fr(2*len(J)//h, 2*size*(size*size-1)//q)
    assert vertex_fraction == Fr(h, M*(M*M+1))
    print(f"  induced vertex fraction={vertex_fraction}, factor pairs checked={q*q}")

    # A 2r-step alternating identity is equivalent to equal r-step products
    # with opposite starting types. Reverse and invert the second half.
    identity = (1, 0, 0, 1)
    def halves(r, first, start=identity):
        if r == 0:
            yield start
        else:
            for t in F - {0}:
                yield from halves(r-1, 1-first, step(start, first, params[first][t]))

    def pack(g):
        a, b, c, d = g
        return ((a*size+b)*size+c)*size+d

    if h == 3 and m == 3:
        def endpoint(first, seq):
            g = identity
            for j, t in enumerate(seq):
                i = (first+j) % 2
                assert t != 0 and t in D
                g = step(g, i, params[i][t])
            return g
        assert endpoint(0, [1, 2, 1, 1, 2, 1, 1]) == endpoint(1, [1, 1, 2, 1, 1, 2, 1])
        print("  length-14 alternating identity witnessed by two seven-step products")
    for r in range(1, through+1):
        left = {pack(g) for g in halves(r, 0)}
        hit = any(pack(g) in left for g in halves(r, 1))
        assert hit == (r > 2*m)
        del left
    print(f"  regular even cycle lengths 2..{4*m} excluded" +
          (f", length {4*m+2} witnessed" if through > 2*m else ""))


if __name__ == "__main__":
    assert __debug__
    gap = Fr(29, 30)**2 - ((Fr(901, 1800))**2 + Fr(2, 3)*Fr(901, 900) + Fr(7, 10)**2/40)
    assert gap > 0
    print("Conductance contradiction margin:", gap)
    for h in range(2, 6):
        q = h*h
        allowed = range(2*h+1, q+1)
        pos = [k for k in allowed if (1-Fr(k, q))*(1-Fr(k, q)-Fr(2, h)) > 0]
        sharper = [k for k in allowed if 1-Fr(k-1, q)-Fr(2, h) > 0]
        print(f"q={q} allowed={list(allowed)} positive={pos} Cor4.2-positive={sharper}")
    for args in ((2, 1, 1, 3), (3, 1, 1, 3), (2, 2, 1, 3),
                 (3, 1, 3, 6), (2, 2, 3, 0)):
        check(*args)
