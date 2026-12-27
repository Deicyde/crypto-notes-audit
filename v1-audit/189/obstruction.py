"""The uniform lift can fail without perfectness, even with a central kernel."""
from itertools import product

# Signed labels 1,2,3,4 stand for the unit and the quaternion elements i,j,k.
labels = (1, -1, 2, -2, 3, -3, 4, -4)
def qmul(x, y):
    a, b = abs(x), abs(y)
    sign = (1 if x*y > 0 else -1)
    if a == 1 or b == 1:
        return sign*a*b
    if a == b:
        return -sign
    return sign*(9 - a - b)*(1 if (b-a) % 3 == 1 else -1)

def cycle(x, s):
    return x if abs(x) == 1 else (1 if x > 0 else -1)*(2 + (abs(x)-2+s) % 3)

# Choose the action so r^-1 i r = j.
G = list(product(labels, range(3)))
one, r, z, I = (1,0), (1,1), (-1,0), (2,0)
def mul(x, y):
    return (qmul(x[0], cycle(y[0], -x[1])), (x[1]+y[1])%3)
inv = {x: next(y for y in G if mul(x,y) == mul(y,x) == one) for x in G}
def conj(x, y):
    return mul(mul(inv[y], x), y)
def project(x):
    return abs(x[0]), x[1]
def qproduct(x,y):
    return project(mul(x,y))

assert all(mul(x, one) == mul(one, x) == x for x in G)
assert all(mul(mul(x,y),v) == mul(x,mul(y,v)) for x,y,v in product(G, repeat=3))
assert all(project(mul(x,y)) == qproduct(project(x), project(y)) for x,y in product(G, repeat=2))
assert {x for x in G if project(x) == one} == {one,z}
assert all(mul(x,z) == mul(z,x) for x in G)
s = mul(r,r)
J, K = conj(I,r), conj(I,s)
assert (J,K) == ((3,0),(4,0))
assert qproduct(I,J) == qproduct(J,I) == K
assert all(qproduct(x,x) == one for x in (I,J,K))
assert len({one,I,J,K}) == 4
lifts = [x for x in G if project(x) == I]
assert all(mul(x,x) == z != one for x in lifts)
def delta(x,a,b):
    return mul(conj(x,b), inv[conj(x,a)])
assert {delta(x,a,b) for x,a,b in product(G,repeat=3)
        if (project(x), project(a), project(b)) == (I,r,s)} == {I}
print("group order",len(G),"quotient order",len(set(map(project,G))))
print("associativity triples",len(G)**3,"homomorphism pairs", len(G)**2)
print("lifts of the first involution", lifts,"squares", [mul(x,x) for x in lifts])
print("all 8 lift choices give delta = i, whose square is -1")
