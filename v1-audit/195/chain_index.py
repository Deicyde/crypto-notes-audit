"""Check the two boundary fields, graded commutator spans and prime-field images."""
from collections import deque
from itertools import product


def field(p, f):
    """F_p[T]/(T^k + f[0] + f[1]*T + ...), represented by packed digits."""
    k = len(f)
    q = p**k
    digits = [[(x // p**i) % p for i in range(k)] for x in range(q)]

    def pack(v):
        return sum((b % p) * p**i for i, b in enumerate(v[:k]))

    def poly(a, b):
        c = [0] * (2*k-1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                c[i+j] += x*y
        for i in reversed(range(k, 2*k-1)):
            for j, d in enumerate(f):
                c[i-k+j] -= c[i]*d
        return pack(c)

    plus = [[pack([x+y for x, y in zip(a, b)]) for b in digits] for a in digits]
    mul = [[poly(a, b) for b in digits] for a in digits]
    assert all(len(set(row)) == q for row in mul[1:])
    return digits, plus, mul


def rank(p, vectors):
    basis = {}
    for v in vectors:
        for i in range(len(v)):
            if v[i] == 0:
                continue
            if i not in basis:
                basis[i] = [a*pow(v[i], -1, p) % p for a in v]
                break
            v = [(a-v[i]*b) % p for a, b in zip(v, basis[i])]
    return len(basis)


def leading(p, f):
    k = len(f)
    q = p**k
    digits, plus, mul = field(p, f)

    def trace(x):
        t = 0
        for _ in range(k):
            t = plus[t][x]
            y = x
            for _ in range(p-1):
                x = mul[x][y]
        assert t < p
        return t

    tr = [trace(i) for i in range(q)]
    ker = [x for x in range(q) if not tr[x]]
    assert len(ker) == q//p
    neg = [plus[x].index(0) for x in range(q)]
    vectors = []
    for x, y in product(ker, range(q)):
        # Multiply the four matrices in the stated rectangle order.
        a, b, c, d = ([1, 0, 0, 0], [0]*4, [0]*4, [1, 0, 0, 0])

        def add_shift(u, v, t):
            return [u[0]] + [plus[u[i]][mul[t][v[i-1]]] for i in range(1, 4)]

        for r, s in ((x, y), (neg[x], neg[y])):
            b, d = add_shift(b, a, r), add_shift(d, c, r)
            a, c = add_shift(a, b, s), add_shift(c, d, s)
        z = mul[x][y]
        assert a == [1, 0, z, 0] and d == [1, 0, neg[z], 0]
        assert b == [0, 0, 0, neg[mul[z][x]]] and c == [0, 0, 0, mul[z][y]]
        vectors.append(digits[a[2]] + digits[b[3]] + digits[c[3]])
    assert rank(p, vectors) == 3*k
    if p == 2:
        # Leading pairs from commutators with arbitrary steps in both directions.
        rows = []
        for x, y in product(range(q), (1, 2)):
            z = mul[x][y]
            for u, v in ((mul[z][y], 0), (0, mul[z][y])):
                rows.append(digits[z] + digits[u] + digits[v])
        assert rank(p, rows) == 3*k
    print(f'q={q}, trace-zero rectangles={len(vectors)}, rank through degree 3={3*k}')
    print(f'  characters: upper bound {6*k+(p-1)**2}, free rank {(q-1)**2}')


    def power(x, n):
        answer = 1
        for _ in range(n):
            answer = mul[answer][x]
        return answer

    # At m=j=3 the first two images are additive. The third is winding mod p.
    h = p**(k//2)
    for offset in (0, 1, 3):
        A = {a for a in range(1, q) if (a-1-offset) % (q-1) >= 2*h}
        assert len(A) == q - 2*h - 1
        triple = [digits[mul[power(a, h)][b]] + [tr[a]*tr[b] % p, int(a in A and b in A)]
                  for a, b in product(range(1, q), repeat=2)]
        assert rank(p, triple) == k+2
    print(f'  rank on three simultaneous quotients at levels 3, 3, 1 for three cuts: {k+2}')


def exponent(m):
    return (m-1)//2 + 2*(m//2) - 2


def prime_image(p, j):
    """Breadth first enumeration in SL2(F_p[z]/z^j) using the two unit steps."""
    if p == 2:
        mask = (1 << j)-1

        def shift(x, y):
            return x ^ ((y << 1) & mask)
        one, zero = 1, 0
    else:
        def shift(x, y):
            return (x[0],) + tuple((a+b) % p for a, b in zip(x[1:], y))
        zero = (0,)*j
        one = (1,) + zero[1:]
    start = (one, zero, zero, one)
    todo, seen = deque([start]), {start}
    while todo:
        a, b, c, d = todo.popleft()
        for g in ((a, shift(b, a), c, shift(d, c)), (shift(a, b), b, shift(c, d), d)):
            if g not in seen:
                seen.add(g)
                todo.append(g)
    return len(seen)


for p, f in [(2, [1, 1, 0, 0, 0, 0]), (3, [2, 1, 0, 0])]:
    leading(p, f)
    indices = {}
    for j in range(2, 66 if p == 2 else 8):
        size = prime_image(p, j)
        t = (1 << ((j-1).bit_length()-1)) if p == 2 else p**exponent(j)
        assert size == p*p*t
        if j < 8 or j in (8, 9, 16, 17, 32, 33, 64, 65):
            indices[j] = t
    print(f'  t_j by level from enumeration: {indices}')
    print(f'  congruence indices at levels 2 to 7 by formula: {[p**(len(f)*exponent(m)) for m in range(2, 8)]}')
