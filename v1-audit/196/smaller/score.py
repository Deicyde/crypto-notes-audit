"""Exact checks for Score.md. No floating point or third-party packages."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import comb, factorial, perm


def inv(g):
    return bytes(g.index(i) for i in range(len(g)))


def sign(g):
    return (-1)**sum(x > y for x,y in combinations(g, 2))


def multiply(a, b):
    out = Counter()
    for g,x in a.items():
        table = g + bytes(256-len(g))
        for h,y in b.items():
            out[h.translate(table)] += x*y
    return {g:x for g,x in out.items() if x}


n, t = 8, 4
N, d, B = comb(n,2), n*(n-3)//2, comb(t,2)
M = comb(n,t+2)
c = Q(2*(n-2),n*(n-1))
alpha2 = 1/(c*B)
delta = (1-alpha2)/(2*M)
assert alpha2 < 1 and (1-M*delta)**2 >= alpha2
labels = range(n)
e = (0,1)
pairs = list(combinations(labels,2))
match0 = {(0,1),(2,3),(4,5),(6,7)}
match1 = {(1,2),(3,4),(5,6),(0,7)}
# Density of F relative to uniform, by image of e
f = {x: int(x in match0)+(n-2)*int(x in match1) for x in pairs}
assert sum(f.values()) == N and f[e] == 1
pair_image = lambda g,x: tuple(sorted((g[x[0]],g[x[1]])))
z = {x: len(set(e)&set(x)) for x in pairs}
P = {x: N*int(x==e)-1-Q(n-1,2*n-4)*(n*z[x]-4) for x in pairs}
assert sum(P.values()) == 0 and P[e] == d
out = [Counter() for _ in range(3)]
point = [Counter() for _ in labels]
trace = [0]*(n+1)
J, J0 = {}, {}
for h in permutations(labels):
    g = bytes(h)
    a = pair_image(g,e)
    if f[a]:
        for i,y in enumerate(h):
            point[i][y] += f[a]
    # Each right factor is right-invariant under e's stabilizer.
    # Its pair-image law determines all probabilities in the product.
    w = f[a], f[pair_image(inv(g),e)], P[a]
    for x in pairs:
        y = pair_image(g,x)
        out[0][y] += w[0]*f[x]
        out[1][y] += w[1]*f[x]
        out[2][y] += w[2]*P[x]
    fixed = sum(i==j for i,j in enumerate(g))
    for i in range(fixed+1):
        trace[i] += P[a]*perm(fixed,i)
    if max(g[:6]) < 6:
        J0[g] = sign(g[:6])
    if min(g[:6]) >= 2:
        J[g] = sign(g[:6])
fac = factorial(n)
assert all(all(row[y] == fac//n for y in labels) for row in point)
for x in pairs:
    assert out[0][x] == fac
    assert out[1][x] == fac*(1+c*P[x])
    assert out[2][x] == fac*P[x]
assert trace[:n-1] == [fac*comb(i,2) for i in range(n-1)]
assert trace[n-1:] == [fac*d]*2
assert len(J0)==len(J)==fac//M and not sum(J.values())
assert multiply(J,J)=={}
assert multiply({inv(g):v for g,v in J.items()},J)=={g:len(J)*v for g,v in J0.items()}
print('n = 8, t = 4, permutations',fac,'signed support',len(J))
print('F squared uniform, F* F = U + cP, P squared = P, J squared zero, J* J = J0')
print('c, alpha squared, delta:',c,alpha2,delta)
for i in range(n+1):
    jtrace = Q(sum(v*perm(sum(x==y for x,y in enumerate(g)),i) for g,v in J0.items()),len(J))
    assert jtrace == (comb(i+1,t+2) if i<n else M)
    excess = [Q(trace[i],fac*B**m)+delta**(2*m)*jtrace for m in (1,2,4,6)]
    if i==t:
        assert excess[0]==1
    if i in [t,t+1]:
        print('length',i,'input and alternating pair score',1+excess[0],1+excess[1])

# log(t)>20 and log(n)<42 follow from 2.7 < e < 2.72.
t = 10**9
n = t*(t-1)-2
assert Q(68,25)**20 < t and Q(27,10)**42 > n
assert n%2==0 and 3*t <= n and 20*t > 10**6*42**2
assert t*20 > 2*40*42
c = Q(2*(n-2),n*(n-1))
B, d = comb(t,2), n*(n-3)//2
assert c*B > 1
assert 1 < Q(d,B**2) < 2 and 3 < Q(n*d,B**3) < 4
assert 10**6*(Q(4,17)*Q(3,80)-Q(1,153)) + 1-Q(4,17) > 2000
print('Threshold instance',n,t)
print('Four-factor identity excess from P alone is between one and two.')
print('Six-factor excess from P alone times n is between three and four.')
