"""Check the codec and the finite compiler. Runtime is not a multitape timing proof."""
from functools import lru_cache
from hashlib import sha256
from itertools import product

B = (False, True)


def bit(b):
    return b"100" if b else b"0"


def spine(xs):
    return b"".join(b"1" + x for x in xs) + b"0"


@lru_cache(maxsize=100000)
def name(x):
    return spine(bit(d == "1") for d in reversed(format(x, "b")))


def quant(q, x):
    return b"1" + bit(q) + name(x)


def literal(x, b):
    return b"1" + name(x) + bit(b)


def clause(c):
    return spine(literal(*l) for l in c)


def raw(qs, cs):
    return b"1" + spine(quant(*q) for q in qs) + spine(clause(c) for c in cs)


def entry(x, b):
    return 4 + 2 * (max(1, x.bit_length()) + bin(x).count("1") + int(b))


def cost(c):
    return 2 + sum(entry(*l) for l in c)


def schedule(m):
    h = max(8, m.bit_length())
    while (1 << h) < 32*(m+1)*h:
        h += 1
    N = 1 << h
    L = 11 + (1 << (32*N*h - 1).bit_length())
    assert N >= 32*(m+1)*h and (h == 8 or N//2 < 32*(m+1)*(h-1))
    assert 32*N*h+11 <= L < 64*N*h+11
    return h, N, L


def orient(b, i):
    return b if i % 2 else not b


def compact(qs, cs, b, N):
    ren = {x: 2*i + (1 if q == b else 2) for i, (q,x) in enumerate(qs)}
    assert len(ren) == len(qs)
    assert all(orient(b, ren[x]) == q for q, x in qs)
    assert list(ren.values()) == sorted(ren.values())
    dummy = [N-42, N-43, N-44]
    core = set()
    for c in cs:
        old = set((ren[x], s) for x, s in c)
        if any((x, not s) in old for x, s in old):
            continue
        for signs in product(B, repeat=3-len(old)):
            core.add(tuple(sorted(old)) + tuple(zip(dummy, signs)))
    return ren, dummy, sorted(core)


def holds(cs, a):
    return all(any(a[x] == s for x, s in c) for c in cs)


def game(qs, predicate, a):
    if not qs:
        return predicate(a)
    q, x = qs[0]
    return (all if q else any)(game(qs[1:], predicate, {**a, x: b}) for b in B)


def local_cases():
    # Both outcomes, both orders of the last two moves, repeated variables,
    # complementary signs, duplicate and empty clauses, and mixed prefixes.
    checks = 0
    ids = [0, 2**301+3]
    lits = list(product(ids, B))
    for q0, q1, b in product(B, repeat=3):
        qs = [(q0, ids[0]), (q1, ids[1])]
        for w in range(4):
            for c in product(lits, repeat=w):
                cs = [c, tuple(reversed(c))]
                ren, dummy, core = compact(qs, cs, b, 2048)
                assert len(core) <= 8 and all(len(set(x for x, _ in r)) == 3 for r in core)
                for a in product(B, repeat=2):
                    old = holds(cs, dict(zip(ids, a)))
                    for d in product(B, repeat=3):
                        new = dict(zip([*ren.values(), *dummy], a+d))
                        assert old == holds(core, new)
                        checks += 1
                active = [(orient(b,i), i) for i in range(1,5)]
                assert game(qs, lambda a: holds(cs,a), {}) == game(
                    active, lambda a: holds(core,{**a, **dict.fromkeys(dummy,False)}), {})
    print(f"Projected matrices agree on {checks} assignment tests and {checks//32} games.")


def streamed(qs, cs, b):
    m = len(raw(qs, cs))
    h, N, L = schedule(m)
    p, q = (N, N-1) if b else (N-1, N)
    assert not orient(b, p) and orient(b, q)
    ren, dummy, core = compact(qs, cs, b, N)
    assert len(core) <= 8*m and all(x < N//2 for x in ren.values())
    for vals in product(B, repeat=len(qs)):
        old = holds(cs, dict(zip(ren, vals)))
        for ds in product(B, repeat=3):
            assert holds(core, dict(zip([*ren.values(), *dummy], vals+ds))) == old

    def guards():
        for r in range(1,N-1):
            yield ((r,True),(p,True),(q,True))

    def filler(i, sign):
        return ((1+i%(N//2), sign), (p, True), (N-2-i//(N//2), False))

    base = (3 + sum(entry(i,orient(b,i)) for i in range(1,N+1)) +
            sum(cost(c) for c in guards()) + sum(cost(c) for c in core))
    assert base <= 3+22*N*h+4*N and base % 2 == 1
    left = L-base
    for k in range(20*N):
        d = cost(filler(k,False))
        assert 4*h <= d <= 16*h and d % 2 == 0
        if left < d:
            break
        left -= d
    else:
        raise AssertionError("not enough slots")
    t = left//2
    assert 2*t == left and t < 8*h <= k

    # Generate the actual code in chunks rather than storing L bytes of digits.
    def chunks():
        yield b"1"
        for i in range(1, N+1):
            yield b"1" + quant(orient(b,i), i)
        yield b"0"
        seen, used = set(), set()

        def checked(c, guard):
            assert len(c) == len({x for x, _ in c}) == 3
            key = tuple(sorted(c))
            assert key not in seen
            seen.add(key)
            assert ((p,True) in c) == guard
            used.update(x for x, _ in c)
            return b"1" + clause(c)

        for c in guards():
            yield checked(c, True)
        for i in range(k):
            yield checked(filler(i, i >= k-t), True)
        for c in core:
            yield checked(c, False)
        assert len(used) == N and min(used) == 1 and max(used) == N
        yield b"0"

    n, prefix = 0, sha256()
    cut = L - (4*N + 16*h + 128*h*h)
    for part in chunks():
        if n < cut:
            prefix.update(part[:cut-n])
        n += len(part)
    assert n == L
    return (b,L), prefix.digest(), (m,h,k,t)


assert name(1) == b"11000" and name(8) == b"10"*3+b"11000"
assert len(name(7)) - len(name(4)) == 4
assert raw([],[]) == b"100"
for x in [*range(1024), *(2**i+3 for i in range(3,500,7))]:
    for s in B:
        assert entry(x,s) == 1+len(quant(s,x)) == 1+len(literal(x,s))
local_cases()
samples = [
    ([], []), ([],[()]), ([],[(),()]),
    ([(False,1)], [((1,True),)]), ([(True,1)], [((1,True),)]),
    ([(False,2)], [((2,False),)]),
    ([(True,0),(False,1)], [((0,True),(1,True)),((0,False),(1,False))]),
]
prefixes = {}
total, changes = 0, []
for qs, cs in samples:
    for b in B:
        key, digest, (m,h,k,t) = streamed(qs, cs, b)
        assert prefixes.setdefault(key,digest) == digest
        total += key[1]
        changes.append(t)
        print(f"m={m} first={'A' if b else 'E'} h={h} L={key[1]} fillers={k} flips={t}")
print(f"Checked {total} actual encoded bits across {len(changes)} outputs.")
assert len(prefixes) < len(changes) and max(changes) > 0
print("All repeated (orientation, length) pairs share the promised prefix.")
