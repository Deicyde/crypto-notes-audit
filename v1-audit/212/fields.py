"""Check Note 212's ordered skip pencils by exact quotient dimensions."""
from itertools import combinations
from functools import lru_cache
from math import comb, prod


def field(q):
    modulus = {2: 0b11, 4: 0b111, 8: 0b1011}[q]

    def product(a, b):
        out = 0
        while b:
            if b & 1:
                out ^= a
            a <<= 1
            if a >= q:
                a ^= modulus
            b >>= 1
        return out

    global mul, inv
    mul = [[product(a,b) for b in range(q)] for a in range(q)]
    inv = [None] + [mul[a].index(1) for a in range(1,q)]


# A variable is a one-bit mask. A polynomial maps monomial masks to coefficients.
def skips(k):
    variables = [1<<i for i in range(2*k+1)]
    for j in range(2*k+1):
        v = variables[:j] + variables[j+1:]
        yield [{v[a] | v[a+1]: 1} for a in range(0,2*k,2)]


def mix(A, B, s):
    C = []
    for f,g in zip(A,B):
        h = {u: mul[1^s][f.get(u,0)] ^ mul[s][g.get(u,0)] for u in f.keys() | g.keys()}
        C.append({u:c for u,c in h.items() if c})
    return C


def rank(rows):
    basis = {}
    for v in rows:
        while v:
            p = max(v)
            c = v[p]
            if p not in basis:
                basis[p] = {i:mul[inv[c]][x] for i,x in v.items()}
                break
            for i,x in basis[p].items():
                value = v.get(i,0) ^ mul[c][x]
                if value:
                    v[i] = value
                else:
                    v.pop(i,None)
    return len(basis)


@lru_cache(None)
def masks(n, omit, d):
    return [sum(t) for t in combinations([1<<i for i in range(n) if i!=omit], d)]


def dimension(A, omit, e):
    n = 2*len(A)+1
    var = 0 if omit is None else 1<<omit
    rows = ({u|w:c for u,c in f.items() if not u & (var|w)}
            for f in A for w in masks(n,omit,e-2)) if e>=2 else []
    return comb(n-(omit is not None), e) - rank(rows)


def count(q,k):
    # Exhaustive degree-two necessary test, pruning only a failed required section.
    field(q)
    B = list(skips(k))
    required = comb(2*k,2)-k
    def extend(A,i):
        if i == len(B):
            return 1
        total = 0
        for s in range(q):
            C = mix(A,B[i],s)
            if all(dimension(C,j,2) <= required for j in range(i+1)):
                total += extend(C,i+1)
        return total
    return extend(B[0],1)


def verify(q,k):
    field(q)
    B = list(skips(k))
    n = 2*k+1
    h = [comb(k,e)*2**e for e in range(n+1)]
    whole = [a+b for a,b in zip(h,[0]+h)]
    bad = [a + (comb(k-1,e-2)*2**(e-2) if e>=2 else 0) for e,a in enumerate(h)]
    def check(A,prefix):
        assert [dimension(A,None,e) for e in range(n+1)] == whole
        for l in range(n):
            assert [dimension(A,l,e) for e in range(n+1)] == (h if l<prefix else bad)
    A = B[0]
    check(A,1)
    if q == 2:
        for j,C in enumerate(B):
            for l in range(n):
                assert [dimension(C,l,e) for e in range(n+1)] == (h if l==j else bad)
    else:
        prev = 1
        for i in range(2,n+1):
            partial = 1 if i%2 else i//2+1
            s = mul[prev^partial][inv[partial]]
            A = mix(A,B[i-1],s)
            check(A,i)
            prev = partial
    # x_i -> x_i + x_new, expanded using x_new^2 = 0.
    t = 1<<(2*k)
    direct = [{a|b:1,a|t:1,b|t:1} for a,b in
              [(1<<i,1<<(i+1)) for i in range(0,2*k,2)]]
    check(direct,n)
    print(f"F{q}, k={k}: all degrees verified. Good section {h[:k+2]}, bad {bad[:k+2]}")


for q,limit in [(2,4),(4,4),(8,2)]:
    counts = [count(q,k) for k in range(1,limit+1)]
    assert counts == [prod((q-r-1)**2 for r in range(1,k+1)) for k in range(1,limit+1)]
    print(f"F{q}, k=1..{limit}: paths passing degree two {counts}")
for q,limit in [(2,4),(4,2),(8,4)]:
    for k in range(1,limit+1):
        verify(q,k)
