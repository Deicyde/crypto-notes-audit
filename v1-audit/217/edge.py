"""Rational certificates and cube checks for Edge.md, with no extra packages."""
from fractions import Fraction as F
from itertools import product
from math import comb, prod


def times(p, q):
    out = {}
    for (a, b), c in p.items():
        for (i, j), d in q.items():
            key = a+i, b+j
            out[key] = out.get(key, 0) + c*d
    return out


# Indices are powers of u,s in this order. h = 125 H, g = 125^2 G.
h = {(0,0):25, (0,1):125, (1,0):125, (1,1):-365, (2,1):-100, (2,2):196}
g = times(h, h)
other = times(times({(0,0):1,(0,1):-2,(0,2):1}, {(0,0):1,(2,0):-1}),
              {(1,1):25000,(2,2):-10000})
for ij, value in other.items():
    g[ij] = g.get(ij, 0) - value


def evaluate(poly, x, y):
    return sum(c*x**a*y**b for (a,b), c in poly.items())


for x,y in product([F(i,4) for i in range(5)],repeat=2):
    v = 1-F(4,5)*x*y
    H = F(6,5)*v*v - (1-y)*(1-x*v)
    assert evaluate(h,x,y) == 125*H
    assert evaluate(g,x,y) == 125**2*(H*H-(1-y)**2*(1-x*x)*(1-v*v))


def bernstein(poly):
    # Coefficients in the bidegree (4,4) Bernstein basis, scaled by 144.
    assert all(0 <= max(a,b) <= 4 for a,b in poly)
    def c(i,j):
        return sum(z*comb(i,a)*comb(j,b)*(144//(comb(4,a)*comb(4,b)))
                   for (a,b),z in poly.items())
    return [[c(i,j) for j in range(5)] for i in range(5)]


def split_rows(rows):
    # Each new row is scaled by 16. Midpoint subdivision by repeated addition.
    halves = [[], []]
    for row in rows:
        left, right = [], []
        for shift in range(4,-1,-1):
            left.append(row[0] << shift)
            right.append(row[-1] << shift)
            row = [a+b for a,b in zip(row,row[1:])]
        halves[0].append(left)
        halves[1].append(right[::-1])
    return halves


def certify(rows, depth=0):
    if min(map(min,rows)) > 0:
        return 1, depth
    assert depth < 12
    children = [certify(child,depth+1) for half in split_rows(rows)
                for child in split_rows(list(zip(*half)))]
    return sum(n for n,d in children),max(d for n,d in children)


for title,poly in [('H',h),('G',g)]:
    cells,depth = certify(bernstein(poly))
    print(f'{title} positive on the closed unit square: {cells} boxes, depth {depth}')


# Two abstract rows testing the scalar inequalities. R2 is the squared score.
x, y = F(36,1000), F(62256,100000)
u, v = 1-x, 1-y
A = 2*y
R2 = 16*u/A
def determinant(x,y,R2):
    u,v = 1-x,1-y
    lhs = R2*v*v/2 - (1-u*v)
    return lhs <= 0 or lhs*lhs <= (1-u*u)*(1-v*v)
assert determinant(x,y,R2) and determinant(F(1),F(0),F(1))
z = y/2 - x
assert z > 0 and 2*(x+z) == y and A == 2*y
assert (1+z)/y > F(20484,10000)
print('Scalar lower test for the ratio:',(1+z)/y)


# Genuine three-dimensional cube covers with the paper's positive exponents.
vertices = list(product((0,1),repeat=3))
def sq(P):
    return sum(a*a for a in P)
def inf(P):
    return F(sum((v-P[j^4])**2 for j,v in enumerate(P)), sq(P))
def cover(pairs, k):
    forms = [[pair[x] for x,y,z in vertices] for pair in pairs]
    forms += [[1-2*v[j] for v in vertices] for j in (1,2)]
    k = list(k)+[1,1]
    assert all(all(row) for row in forms)
    assert all(any(row[j]*row[j^d] < 0 for row in forms) for j in range(8) for d in (1,2,4))
    assert all(1 <= i <= (64*len(k)-1).bit_length() for i in k)
    P = [prod(row[j]**a for row,a in zip(forms,k)) for j in range(8)]
    Q = [[p//a for p,a in zip(P,row)] for row in forms]
    scores = [F((row[0]-row[4])**2*sq(q),sq(P)) for row,q in zip(forms,Q)]
    g = scores.index(max(scores))
    b = inf(Q[g])
    assert determinant(inf(P)/2,b/2,scores[g])
    return scores, g, inf(P), b, inf(Q[0])


scores,g0,I,b,A = cover([(1,-1),(1,101),(101,1)], [2,1,1])
assert scores[1] == scores[2] > scores[0] == 4 and g0==1
assert I==0 and A==4 and b==F(10000,5101)
print('Noncutting maximizer: squared score',scores[g0], 'source influence',I, 'partner influence',b)
scores,g0,I,b,A = cover([(1,-1)], [2])
assert scores[0]==4 and I==0 and A==b==4
print('Edge equality: squared score', scores[0], 'source influence',I, 'partner influence',b)
for a,d in [(3732,1000),(37320508,10**7)]:
    t = F(a,d)
    scores,g0,I,b,A = cover([(d*d,-a*a),(a,d)], [1,1])
    R=t+1/t
    assert g0==0 and scores[0] == R*R and b==2-4/R and I==2+4/R
    assert b-F(3,2)+8/scores[0] == (1-4/R)**2/2
    print('Tangent test at ratio',t, 'with exact slack',b-F(3,2)+8/scores[0])
