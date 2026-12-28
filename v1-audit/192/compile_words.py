"""Compile a polynomial into one strictly regular binary word equation.

Call build(d, terms).instance(). A term is (coefficient, exponent vector).
The result is (left, right, constraints). Each side is a list of tokens, either
'a', 'b' or an integer variable name. Each constraint is a list of [name,
coefficient] pairs, interpreted as a sum equal to zero. Name -1 means the
constant 1. It never occurs as a word variable. Only the checker uses samples.
"""
from hashlib import sha256
from json import dumps, loads

K = 2 * 10**13


class Form(dict):
    def __add__(self, other):
        if isinstance(other, int):
            other = {-1: other}
        ans = Form(self)
        for i, a in other.items():
            ans[i] = ans.get(i, 0) + a
            if not ans[i]:
                del ans[i]
        return ans

    __radd__ = __add__

    def __rmul__(self, a):
        return Form({i: a*b for i, b in self.items() if a*b})

    def __sub__(self, other):
        return self + (-1)*other

    def at(self, values):
        return sum(a if i == -1 else a*values[i] for i, a in self.items())


def var(i):
    return Form({i: 1})


def links(x, y, z):
    return [(x, y, z), (x+z, x-z, 2*y+z-x), (y+z, x-y, y-z)]


class Compiler:
    def __init__(self, d):
        self.n = d
        self.prefix = list(range(d))
        self.left, self.right, self.rows = [], [], []
        self.length = {}
        self.trace = []

    def fresh(self, length=None):
        i = self.n
        self.n += 1
        if length is None:
            self.prefix.append(i)
        else:
            self.length[i] = length
            self.rows.append(var(i)-length)
        return i

    def pair(self, left, right):
        def size(w):
            return sum((1 if isinstance(i, str) else self.length[i] for i in w), Form())
        assert size(left) == size(right)
        self.left.extend(left)
        self.right.extend(right)

    def border(self, p, m, symbols):
        small = [x-m for x in p]
        big = [sum(p)-x for x in p]
        A, B, L, V = [[self.fresh(x) for x in xs]
                       for xs in (small, small, big, [t-1 for t in big])]
        for i in range(3):
            j = (i+1) % 3
            self.pair([A[i], symbols[i], V[i]], [L[j], A[j]])
            self.pair([L[i], B[i]], [B[j], symbols[j], V[j]])

    def square(self, t):
        s, slack, y, z = [self.fresh() for _ in range(4)]
        self.trace.append(('square', s, t))
        u = t+K
        v = var(s) + (2*K)*t + K**2
        for j in range(3):
            for p in links(v+var(slack), var(y), var(z)+j):
                for letters in ('abb', 'bab'):
                    self.border(p, 300*u, letters)
        for j in range(4):
            width, total = u+j-1, v+j*u
            X, Z1, Z2, Y = [self.fresh(l) for l in (width, total, total, width)]
            self.pair(['a', X, Z1], [Z1, 'a', Y])
            self.pair([Z2, 'b', Y], ['b', X, Z2])
        return var(s)

    def times(self, t, r):
        a, b, c = self.square(t), self.square(r), self.square(t+r)
        w = self.fresh()
        self.trace.append(('product', w, t, r))
        self.rows.append(2*var(w)+a+b-c)
        return var(w)

    def power(self, x, e):
        assert e > 0
        t = x
        for bit in bin(e)[3:]:
            t = self.square(t)
            if bit == '1':
                t = self.times(t, x)
        return t

    def instance(self):
        l, r = self.prefix+self.left, self.prefix+self.right
        for side in (l, r):
            assert sorted(i for i in side if isinstance(i, int)) == list(range(self.n))
            assert all(i in ('a', 'b') for i in side if not isinstance(i, int))
        assert all(-1 <= k < self.n for row in self.rows for k in row)
        return l, r, [sorted(row.items()) for row in self.rows]


def build(d, terms):
    assert isinstance(d, int) and d >= 0
    prog = Compiler(d)
    total = Form()
    for c, exponents in terms:
        assert isinstance(c, int) and len(exponents) == d
        assert all(isinstance(e, int) and e >= 0 for e in exponents)
        if not c:
            continue
        factors = [prog.power(var(i), e) for i, e in enumerate(exponents) if e]
        if factors:
            value = factors[0]
            for f in factors[1:]:
                value = prog.times(value, f)
            total = total + c*value
        else:
            total = total + c
    prog.rows.append(total)
    return prog


def certify_square(t):
    # Construct the paper's natural triple and check all nine descent certificates.
    u = t+K
    m = 300*u
    x, y, z = 1400*u, 800*u, 400*u
    steps = 0
    while x < u*u:
        x, y, z = x+y+z, x, y
        steps += 1
    for j in range(3):
        for a, b, c in links(x, y, z+j):
            for _ in range(steps):
                a, b, c = b, c, a-b-c
            assert c >= m and max(2*c-b, 2*b-a, a-b-c) < m
    for j in range(4):
        assert (u*u+j*u) % (u+j) == 0
    return t*t, x-u*u, y, z


def check(prog, point, expected):
    values = dict(enumerate(point))
    for tag, i, *args in prog.trace:
        if tag == 'square':
            values.update(enumerate(certify_square(args[0].at(values)), i))
        else:
            values[i] = args[0].at(values)*args[1].at(values)
    for i, f in prog.length.items():
        values[i] = f.at(values)
    assert len(values) == prog.n and min(values.values(), default=0) >= 0
    assert all(row.at(values) == 0 for row in prog.rows[:-1])
    assert prog.rows[-1].at(values) == expected
    return max(values.values(), default=0)


def verify64(instance, c):
    """Check the serialized layout independently, without the compiler trace.

    Index lists come from the two concatenations in Translation.lean.
    Equality of affine forms is checked on zero and the full coordinate basis
    of the arithmetic names. Local word lengths occur as separate unit pivots.
    """
    left, right, rows = instance
    names = [0]+[1+236*g+i for g in range(6) for i in range(4)]
    lhs, rhs = list(names), list(names)
    for g in range(6):
        base = 5+236*g
        for h in range(18):
            off = base+12*h
            a, b, d = 'abb' if h % 2 == 0 else 'bab'
            l = [0, a, 9, 6, 3, 1, b, 10, 7, 4, 2, d, 11, 8, 5]
            r = [7, 1, 4, b, 10, 8, 2, 5, d, 11, 6, 0, 3, a, 9]
            lhs += [i if isinstance(i, str) else i+off for i in l]
            rhs += [i if isinstance(i, str) else i+off for i in r]
        for j in range(4):
            i = base+216+4*j
            lhs += ['a', i, i+1, i+2, 'b', i+3]
            rhs += [i+1, 'a', i+3, 'b', i, i+2]
    assert (lhs, rhs) == (left, right)
    for basis in [None]+names:
        val = {i: int(i == basis) for i in names}
        val[-1] = 1
        for g in range(6):
            s = 1+236*g
            t = val[s-236 if g else 0]
            u = 20000000000000+t
            v = u*u-t*t+val[s]
            x, y, z = v+val[s+1], val[s+2], val[s+3]
            expected = []
            for w in [z, z+1, z+2]:
                # Derive the two links from S and S^2 (cubic.tex).
                P = (x, y, w)
                SP = (y, w, x-y-w)
                S2P = (w, x-y-w, y-w-(x-y-w))
                for q in (P, tuple(a+b for a,b in zip(P,S2P)), tuple(a+b for a,b in zip(SP,S2P))):
                    e = [a-300*u for a in q]
                    p = [q[1]+q[2], q[0]+q[2], q[0]+q[1]]
                    expected.extend((e+e+p+[a-1 for a in p])*2)
            for j in range(4):
                expected.extend([u-1+j, v+u*j, v+u*j, u-1+j])
            for i, size in enumerate(expected):
                row = dict(rows[232*g+i])
                assert row.pop(s+4+i) == 1
                assert sum(val[key]*coef for key, coef in row.items()) == -size
        assert sum(val[key]*coef for key, coef in rows[-1]) == c+val[1181]


def test():
    from itertools import product
    from math import prod
    if not __debug__:
        raise RuntimeError("Run with assertions")
    for c in (0, -1, -2):
        prog = build(1, [(1, [64]), (c, [0])])
        l, r, eqs = prog.instance()
        data = dumps([l, r, eqs], separators=(',', ':')).encode()
        verify64(loads(data), c)
        print("Symbolic layout and all affine rows verified on zero and 25 basis vectors")
        print("x^64%+d" % c, "names", prog.n, "tokens", len(l), len(r), "constraints", len(eqs))
        print("JSON bytes", len(data), "SHA256", sha256(data).hexdigest())
        assert (prog.n, len(l), len(r), len(eqs)) == (1417, 1789, 1789, 1393)
        for t in (0, 1, 2):
            peak = check(prog, [t], t**64+c)
            print("  at", t, "residual", t**64+c, "largest length", peak)
    cases, gates = 0, 0
    for d, terms in [(0, []), (0, [(5, [])]), (2, []),
                     (2, [(1, [3, 0]), (-2, [1, 1]), (7, [0, 0]), (0, [7, 6])]),
                     (3, [(2, [2, 1, 3]), (-3, [1, 0, 2]), (-2, [2, 1, 3])])]:
        prog = build(d, terms)
        prog.instance()
        for point in product(range(4), repeat=d):
            v = sum(c*prod(x**e for x, e in zip(point, es)) for c, es in terms)
            check(prog, point, v)
            cases += 1
            gates += sum(r[0] == 'square' for r in prog.trace)
    print("Additional sample points", cases, "square certificates", gates)


if __name__ == '__main__':
    test()
