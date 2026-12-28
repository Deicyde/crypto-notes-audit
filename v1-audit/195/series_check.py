"""Two calculations of all restricted coefficients in Note 195, over prime subfields."""
from functools import lru_cache
from collections import Counter
from math import comb


def addto(out, key, value):
    value = (out.get(key, 0) + value) % p
    if value:
        out[key] = value
    else:
        out.pop(key, None)


# Sparse polynomials in X,Y,t,z with z^m=0.
def term(x=0, y=0, t=0, z=0, c=1):
    return {(x, y, t, z): c % p} if c % p else {}


def add(A, B):
    out = A.copy()
    for k, v in B.items():
        addto(out, k, v)
    return out


def mul(A, B):
    out = {}
    for (i, j, a, b), c in A.items():
        for (r, s, e, f), d in B.items():
            if b+f < m:
                addto(out, (i+r, j+s, a+e, b+f), c*d)
    return out


def product(*matrices):
    A = (term(), {}, {}, term())
    for B in matrices:
        A = tuple(add(mul(A[i], B[j]), mul(A[i+1], B[j+2]))
                  for i in (0, 2) for j in (0, 1))
    return A


def step(axis, value):
    # 'value' already includes the h-power in an upper step.
    A = [term(), {}, {}, term()]
    A[1 + axis] = mul(value, term(z=1))
    return tuple(A)


def factors(k):
    for level in reversed(range(k)):
        r = q**level
        yield step(0, add(term(x=h*r), term(x=h*r*q, c=-1)))
        yield step(1, add(term(y=r), term(y=r*q, c=-1)))


def box(A):
    return tuple({key: v for key, v in term.items() if key[0] < P and key[1] < P}
                 for term in A)


def frobenius(A):
    # Raise coefficients of z^i separately, as in the 2m by 2m representation.
    return tuple({(q*x, q*y, q*t, z): v for (x, y, t, z), v in entry.items()}
                 for entry in A)


def coefficient(A, entry, power):
    return {(i, j, a, 0): v for (i, j, a, b), v in A[entry].items() if b == power}


def evaluate(A, monomial):
    out = term()
    for index, count in Counter(monomial).items():
        factor = coefficient(A, *index)
        while count:
            count, digit = divmod(count, p)
            for _ in range(digit):
                out = mul(out, factor)
            factor = {(i*p, j*p, t*p, 0): v for (i, j, t, _), v in factor.items()}
    return out


@lru_cache(None)
def translate(p, b, n):
    """Coefficients of (S-b)^n, using the base-p expansion."""
    terms = [(0, 1)]
    r = 1
    while n:
        n, d = divmod(n, p)
        terms = [(i + r*j, a*comb(d, j)*pow(-b, d-j, p) % p)
                 for i, a in terms for j in range(d+1)]
        r *= p
    return terms


def calculation(axis, b, monomial, source, corrected):
    # Treat t as the parameter in T(t) before the entrywise P-power.
    # P multiplies its exponent, leaving the z-positions unchanged.
    expansion = evaluate(source, monomial)
    along = {}
    for (i, j, w, _), v in expansion.items():
        if axis:
            i, j = j, i
        addto(along, (i % P, j % P, i//P+w), v*pow(b, j//P, p))
    # Independent route via the telescoped matrix, transverse truncation,
    # and re-expansion in the basis (b+Y)^j or (b+X)^j.
    other = {}
    for (i, j, w, _), v in evaluate(corrected, monomial).items():
        assert w == 0
        if axis:
            i, j = j, i
        if j < P:
            for r, c in translate(p, b, j):
                addto(other, (i % P, r, i//P), v*c)
    assert along == other
    assert all(n <= 2*h for i, j, n in along)
    # Compare the finite truncation at every prime-subfield parameter.
    for t in range(p):
        root = sum(v*pow(t, n, p) for (i, j, n), v in along.items()
                   if i == j == 0) % p
        a, c = (b, t) if axis else (t, b)
        direct = sum(v*pow(-a, i, p)*pow(-c, j, p)*pow(t, w, p)
                     for (i, j, w, _), v in expansion.items() if i < P and j < P) % p
        assert root == direct
    return len(along), max((n for i, j, n in along), default=0)


for p, h in ((2, 8), (3, 9)):
    m, q = 6, h*h
    U = lambda c: step(0, term(c=pow(c, h, p)))
    V = lambda c: step(1, term(c=c))
    base = product(U(1), V(1), U(-1), V(-1))
    # Genuine coordinate monomials in the block representation.
    tests = [[(0, 2)]*(h-1), [(1, 3), (2, 3), (0, 2)],
             [(0, 4), (3, 4)], [(1, 5)], [(2, 5)], [(2, 1), (0, 2), (1, 1)]]
    for k in (1, 2):
        P = q**k
        W = product(*factors(k))
        B = product(*factors(1))
        assert product(frobenius(W), B) == product(*factors(k+1))
        assert box(product(frobenius(W), B)) == box(W)
        if k == 2:
            reverse = product(B, frobenius(B))
            assert box(product(frobenius(reverse), B)) != box(reverse)
            assert W[0].get((h, q, 0, 2)) == p-1
            assert (h, q, 0, 2) not in reverse[0]
        for axis in (0, 1):
            b = p-1
            g = product(base, U(b) if axis else V(b))
            source = product(g, step(axis, term(t=1 if axis else h)), W)
            corrected = product(g, step(axis, term(y=P) if axis else term(x=P*h)), W)
            for entry in corrected:
                for x, y, _, _ in entry:
                    if axis:
                        assert y <= 1 + 2*h*x
                    else:
                        assert x <= h + 2*h*y
            family = tests if k == 1 else tests + [
                [(0, 2)]*(q-h), [(3, 2)]*(q-h), [(1, 3)]*h, [(2, 3)]*h]
            assert all(len(test)*h < P for test in family)
            vals = [calculation(axis, b, test, source, corrected) for test in family]
            print(f'q={q}, k={k}, {"column" if axis else "row"}: '
                  f'{len(family)} monomials, {sum(n for n, _ in vals)} nonzero terms, '
                  f'maximum degree {max(d for _, d in vals)}')
