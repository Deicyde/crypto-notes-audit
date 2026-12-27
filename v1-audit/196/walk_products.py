"""Exact group-algebra check for two walks on six points. No third-party imports."""
from collections import Counter
from itertools import permutations
from math import comb, factorial, perm

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled.")

n, t = 6, 2
m = t + 2
identity = tuple(range(n))
group = list(permutations(identity))
N = factorial(n)
D = 64*N
d_inv = 64*comb(n, m)


def mul(g, h):
    return tuple(g[i] for i in h)


def inv(g):
    return tuple(g.index(i) for i in identity)


def swap_pairs(a):
    # Move missing pair 0,1 of B0 to the missing pair of Ba.
    return tuple(i + 2*a if i < 2 else i - 2*a if i//2 == a else i for i in identity)


def sign(g):
    if set(g[:2]) != {0, 1}:
        return 0
    return (-1)**sum(x > y for i,x in enumerate(g[2:]) for y in g[i+3:])


def entry(a, b, g):
    return sign(mul(mul(swap_pairs(a), g), swap_pairs(b)))


def initial(z, weights):
    # Entries (A,B) are numerators A+B*sqrt(z) over D.
    law = {}
    for g in group:
        f = (0 if g[0] == 0 else n-2 if g[0] == 1 else -1) if z == 3 else n*(g[0] == 1)-1
        a, b = 64 + sum(c*entry(u,v,g) for c,u,v in weights), 32*f
        assert a > 0 and (b >= 0 or a*a > z*b*b)
        law[g] = a, b
    assert sum(a for a,b in law.values()) == D and not sum(b for a,b in law.values())
    return law


def product(x, y, z):
    A, B = Counter(), Counter()
    for g,(a,b) in x.items():
        for h,(c,d) in y.items():
            u = mul(g,h)
            A[u] += a*c + z*b*d
            B[u] += a*d + b*c
    return {g:(A[g],B[g]) for g in group}


def cycle_type(g):
    unused = set(identity)
    sizes = []
    while unused:
        i = min(unused)
        j, r = i, 0
        while j in unused:
            unused.remove(j)
            r += 1
            j = g[j]
        sizes.append(r)
    return tuple(sorted(sizes))


def aggregate(x, key):
    A, B = Counter(), Counter()
    for g,(a,b) in x.items():
        k = key(g)
        A[k] += a
        B[k] += b
    return A, B


def fixed(g):
    return tuple(i for i in identity if g[i] == i)


def rows(x,k):
    for v in permutations(identity,k):
        yield aggregate(x, lambda g:tuple(g[i] for i in v))


def score(x,k,z):
    a = b = 0
    for A,B in rows(x,k):
        for v,c in A.items():
            e = B[v]
            a += c*c + z*e*e
            b += 2*c*e
    assert b == 0
    return a


def traces(x,k):
    return tuple(sum(ab[i]*perm(len(fixed(g)),k) for g,ab in x.items()) for i in range(2))


def test():
    P = initial(3,[(5,1,0)])
    Q = initial(3,[(3,1,0),(4,2,1)])
    U = {g:(D//N,0) for g in group}
    U2 = {g:(D**2//N,0) for g in group}
    assert aggregate(P, cycle_type) == aggregate(Q, cycle_type) == aggregate(U, cycle_type)
    assert aggregate(P, fixed) == aggregate(Q, fixed)
    assert list(rows(P,t)) == list(rows(Q,t))
    print("P,Q: full support, equal masses by fixed set, uniform cycle counts, all 30 input rows agree")
    PP = product(P,P,3)
    QQ = product(Q,Q,3)
    RP = product({g:P[inv(g)] for g in group},P,3)
    assert PP == U2
    assert QQ != PP and all(QQ[g] == (D**2//N + 12*factorial(m)*factorial(n-m)*entry(2,0,g),0) for g in group)
    assert aggregate(QQ,cycle_type) == aggregate(PP,cycle_type)
    assert aggregate(QQ,fixed) == aggregate(PP,fixed)
    assert all(v == (D**3//N,0) for v in product(QQ,Q,3).values())
    print("All 720 probabilities verified for P^2, Q^2, Q^3. The first and last laws are uniform.")
    print("k, common input excess beyond min(k,5)/2 in d^2, Q^2 excess in d^4, reverse product excess beyond min(k,5)/4 in d^4")
    for k in range(n+1):
        h = min(k,n-1)
        b = sum(comb(k,i) for i in (m-1,m) if k-i <= n-m)
        s = score(P,k,3)
        assert s == score(Q,k,3)
        assert (2*s-(2+h)*D**2)*d_inv**2 == 2*D**2*25*b
        q = score(QQ,k,3)
        assert (q-D**4)*d_inv**4 == D**4*144*b
        r = score(RP,k,3)
        assert (4*r-(4+h)*D**4)*d_inv**4 == 4*D**4*625*b
        print(k,25*b,144*b,625*b)
    for x,y in [(0,5),(3,4),(4,3),(5,0)]:
        A = initial(3,[(x,0,1),(y,0,2)])
        assert aggregate(A,fixed) == aggregate(P,fixed)
        assert aggregate(A,cycle_type) == aggregate(P,cycle_type)
        assert list(rows(A,t)) == list(rows(P,t))
        AP = product(A,P,3)
        assert all(AP[g] == (D**2//N + 5*x*factorial(m)*factorial(n-m)*entry(0,0,g),0) for g in group)
        for k in (3,4):
            jump = score(AP,k,3)-D**4
            assert jump*d_inv**4 == D**4*25*x*x*comb(k+1,4)
        print(f"Fixed two-point transitions, weights {x},{y}: third score excess {25*x*x} d^4")
    # Choose p=0 and use ell=4, h=2. Count both shuffles by direct enumeration.
    R = initial(2,[(5,1,0)])
    assert score(R,2,2) == 2*D**2
    S = product(R,R,2)
    assert traces(S,4) == (D**2*27//25,0)
    for pi in [(0,1,2,3),(1,0,2,3)]:
        A = B = 0
        for x in permutations(identity,4):
            y = tuple(x[i] for i in pi)
            for g,(a,b) in R.items():
                if tuple(g[i] for i in x) == y:
                    A += a
                    B += b
        f = sum(i==j for i,j in enumerate(pi))
        assert (A,B) == (D,-D*f//10)
    print("p=0: input score 2, square trace 27/25, raw shuffled traces 1-4*sqrt(2)/10 and 1-2*sqrt(2)/10")


if __name__ == '__main__':
    test()
