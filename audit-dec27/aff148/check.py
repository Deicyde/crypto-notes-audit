"""Exact arithmetic for the three-bit example and the one-free-variable cut."""
from itertools import product
from fractions import Fraction as Q

O = (0,0,0,0)
I = (1,0,0,1)
A = (1,2,0,0)
B = (0,0,2,1)
D = (3,3,3,3)


def mul(x,y):
    a,b,c,d = x
    e,f,g,h = y
    return ((a*e+b*g)%5,(a*f+b*h)%5,(c*e+d*g)%5,(c*f+d*h)%5)


def rank(a):
    a = [list(row) for row in a]
    i = 0
    for j in range(len(a[0])):
        r = next((k for k in range(i,len(a)) if a[k][j]%5),None)
        if r is None:
            continue
        a[i],a[r] = a[r],a[i]
        s = pow(a[i][j],-1,5)
        a[i] = [(s*t)%5 for t in a[i]]
        for k in range(i+1,len(a)):
            c = a[k][j]
            a[k] = [(u-c*v)%5 for u,v in zip(a[k],a[i])]
        i += 1
    return i


def rk(x):
    return rank([x[:2],x[2:]])


def negative(*args):
    return tuple(-sum(t)%5 for t in zip(*args))


def similarity(x,g):
    a,b,c,d = g
    t = pow(a*d-b*c,-1,5)
    gi = tuple(t*z%5 for z in (d,-b,-c,a))
    return mul(mul(g,x),gi)


allm = list(product(range(5),repeat=4))
proj = {x for x in allm if mul(x,x)==x}
triples = {(a,b,negative(I,a,b)) for a in proj for b in proj if negative(I,a,b) in proj}
assert (A,B,D) in triples
assert all(tuple(map(rk,tr))==(1,1,1) for tr in triples)
assert all(mul(a,b)!=mul(b,a) for a,b,_ in triples)
orbit = {tuple(similarity(x,g) for x in (A,B,D)) for g in allm if rk(g)==2}
assert triples == orbit
print('matrices',len(allm),'idempotents',len(proj),'ordered triples',len(triples),'similarity orbits',1)

def ev(t,z):
    return t[z]+t[z+6]-t[z+2]-t[z+4]


valid = [t for t in product(range(2),repeat=8) if (ev(t,0)-ev(t,1))%5==0]
assert all(ev(t,0)==ev(t,1) for t in valid)
p = (I,O,O,D,O,B,A,O)
r = tuple(map(rk,p))
assert ev(r,0)==3 and ev(r,1)==-2
print('Boolean quadratics',len(valid),'rank table',r,'pinned coefficients',Q(ev(r,0),8),Q(ev(r,1),8))

def matrix(a,b,base,cut):
    # Multiplication on the two fibers in the basis 1, z-base.
    top,bot = (a,b) if base==0 else (b,a)
    diff = O if cut else tuple((v-u)%5 for u,v in zip(a,b))
    return [top[:2]+(0,0),top[2:]+(0,0),diff[:2]+bot[:2],diff[2:]+bot[2:]]


def times(x,y):
    return [tuple(sum(a*b for a,b in zip(r,c))%5 for c in zip(*y)) for r in x]


def delta(a,b,base):
    fine,coarse = [matrix(a,b,base,flag) for flag in (True,False)]
    both = times(coarse,fine)
    for z in (fine,coarse,both):
        assert times(z,z)==z
        assert rank(z)==rk(a)+rk(b)
    def above(z):
        return rank([row[:2] for row in z[2:]])
    h = above(fine)-above(both)
    assert h == (rank(coarse)-rank(coarse[2:]))-(rank(fine)-rank(fine[2:]))
    return h


def correction(t):
    return Q(sum((-1)**i*delta(t[j],t[j+1],b) for j,i in [(0,0),(2,1),(4,1),(6,0)]
                 for b in range(2)),16)


flat = ((1,0,0,0),)*8
move = flat[:7]+((1,0,1,0),)
for t in (p,flat,move):
    assert all(a in proj for a in t)
    print('rank profile',tuple(map(rk,t)),'signed correction multiplier',correction(t))
assert correction(p)==Q(-1,16)
assert correction(flat)==0 and correction(move)==Q(-1,8)
