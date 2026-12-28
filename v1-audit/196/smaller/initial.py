"""Check the generating sets, one-point walk and first collision threshold."""
from itertools import permutations
from fractions import Fraction as F
from math import factorial

def product(g, h):
    return tuple(g[i] for i in h)

def families(n, even):
    q = n//2
    one = tuple(range(n))
    adj = []
    for i in range(n-1):
        s = list(one)
        s[i], s[i+1] = s[i+1], s[i]
        adj.append(tuple(s))
    def letter(s):
        return product(adj[0], s) if even else s
    def allowed(g):
        return not even or sum(g[i] > g[j] for i in range(q) for j in range(i+1,q)) % 2 == 0
    H = {g + one[q:] for g in permutations(range(q)) if allowed(g)}
    large = H | {letter(s) for s in adj[q-1:]}
    small = {one} | {letter(s) for s in adj}
    assert small <= large and len(large) == factorial(q)//(1 + even) + n - q
    assert {tuple(g.index(i) for i in one) for g in large} == large
    if even:
        assert all(product(s, adj[0]) in large for s in adj)
        assert product(adj[1], adj[0]) not in small
    return large, small

def distances(n, steps):
    seen = layer = {tuple(range(n))}
    d = 0
    while (nxt := {product(g,h) for g in layer for h in steps} - seen):
        seen = seen | nxt
        layer = nxt
        d += 1
    return len(seen), d

def counts(n, even):
    q = n//2
    h = factorial(q)//(1 + even)
    k = h+n-q
    M = [[h//q if max(i,j)<q else h*int(i==j) for j in range(n)] for i in range(n)]
    for u in range(q-1,n-1):
        t = list(range(n))
        t[u],t[u+1] = t[u+1],t[u]
        if even:
            t[0],t[1] = t[1],t[0]
        for i,j in enumerate(t):
            M[i][j] += 1
    assert all(sum(row)==k for row in M)
    assert all(M[i][j]==M[j][i] for i in range(n) for j in range(n))
    return M, k

# Nonnegative matrices with a common scale. Round outwards after every product.
Q = 1 << 128

def scaled_mul(A, B, up):
    cols = list(zip(*B))
    bias = Q-1 if up else 0
    return [[(sum(x*y for x,y in zip(r,c)) + bias)//Q for c in cols] for r in A]

def first_crossing(M,k,lower,upper):
    n = len(M)
    idle = [[Q*int(i==j) for j in range(n)] for i in range(n)]
    lo = [[x*Q//k for x in row] for row in M]
    hi = [[(x*Q+k-1)//k for x in row] for row in M]
    powers = []
    for b in range(upper.bit_length()):
        powers.append((lo,hi))
        lo,hi = scaled_mul(lo,lo,False),scaled_mul(hi,hi,True)

    def above(m):
        L = H = idle
        for b,(A,B) in enumerate(powers):
            if m >> b & 1:
                L,H = scaled_mul(L,A,False),scaled_mul(H,B,True)
        low = sum(x*x for r in L for x in r)
        high = sum(x*x for r in H for x in r)
        assert low <= high and (low > 2*Q*Q or high <= 2*Q*Q)
        return low > 2*Q*Q

    a = lower
    b = upper
    assert above(a) and not above(b)
    while a+1 < b:
        z = (a+b)//2
        if above(z):
            a = z
        else:
            b = z
    return b

for n in (6,7):
    for even in (False,True):
        S,T = families(n,even)
        M,k = counts(n,even)
        assert M == [[sum(g[i]==j for g in S) for j in range(n)] for i in range(n)]
        size,d = distances(n,S)
        sz,e = distances(n,T)
        assert size==sz==factorial(n)//(1+even) and d <= n*(n-1)//2
        assert all(distances(n,T-{g})[0] < size for g in T if g != tuple(range(n)))
        # Ordered pairs under the reduced, genuinely directed steps for A_n.
        pairs = list(permutations(range(n), 2))
        J = [[sum((g[i],g[j]) == target for g in T) for target in pairs] for i,j in pairs]
        assert any(J[i][j] != J[j][i] for i in range(len(J)) for j in range(i)) == even
        b = first_crossing(J, len(T), 0, (len(T)*len(J)**2+1)//2)
        print('A' if even else 'S', n, 'order', size, 'directed diameters', d,e,
              'reduced first m with a2 <= 2',b)
for n in (10,12,16,20):
    for even in (False,True):
        M,k = counts(n,even)
        b = first_crossing(M, k, k*(n-n//2+1)**2//400, (k*n*n+1)//2)
        print('A' if even else 'S', n, 'size', k, 'first m with a1 <= 2', b)

# The finite example. The first four terms give exp(7/10)>2.
# For exp(1), bound the tail starting at 1/4! by a geometric series.
assert sum(F(7,10)**i/factorial(i) for i in range(4)) > 2
partial = sum(F(1,factorial(i)) for i in range(4))
assert F(5,2) < partial and partial + F(1,24)*F(5,4) < F(11,4)
assert F(7,10)*36 < 26 and F(2,3)*36 == 24
assert F(11,4)**3 < 24 and F(5,2)**4 > 26
n = 2**36
T = 226_000_000
assert 10**6*26**2 < 3*(T-1) and 3*T < n
log_size = F(2,3)*(34*2**34-1)
assert (4*T+4+31*4)*26 < 60*10**9 < 389*10**9 < log_size
assert 10**7*26**3 < 3*60*10**9
assert (n//2+1)**2 > 400
print('n', n, 't <', T, 'log(size) >', int(log_size))
