"""Exact test of the conditional probability charges for a full cover."""
from fractions import Fraction
from functools import cache
from itertools import product
from math import gcd, prod

if not __debug__:
    raise SystemExit('Assertions required.')
m = 5
A = (64*m-1).bit_length()
assert A == 9
forms = [(1,-100,0), (1,-5,0), (3,-2,0), (1,-2,1), (1,-2,2)]
V = list(product(range(2),repeat=3))
def values(v):
    return [u+w*v[i] for u,w,i in forms]
assert all(all(values(v)) for v in V)
cuts = []
for v in V:
    for i in range(3):
        if v[i]:
            continue
        z = tuple(int(j==i) or a for j,a in enumerate(v))
        cuts.append(sum(a*b < 0 for a,b in zip(values(v),values(z))))
assert sorted(cuts)==[1]*8+[2]*4
print('Five distinct planes, all 12 edges cut. Multiplicities:',sorted(cuts))

# The last two forms have modulus 1 everywhere and zero x-slope.
def shift(k,i,a):
    return tuple(b + a*(j==i) for j,b in enumerate(k))
def mass(k):
    return prod(1 << max(t-1,0) for t in k)
assert sum(mass((i,)) for i in range(A+1)) == 2**A
assert Fraction(2**A-1,2**A)**m >= Fraction(63,64)
@cache
def pair(k):
    return tuple(prod((a+w*x)**t for (a,w,_),t in zip(forms[:3],k,strict=True)) for x in [0,1])
def norm(k):
    a,b=pair(k)
    return a*a+b*b
def energy(k):
    a,b=pair(k)
    return 2*(a-b)**2
def scores(k):
    return tuple(w*w*norm(shift(k,i,-1)) for i,(_,w,_) in enumerate(forms[:3]))
def eligible(k):
    return [i for i,s in enumerate(scores(k)) if s>=8*norm(k)]

q = (1,1,7)
def contributors(q):
    return [(shift(q,i,1),i) for i in range(3) if 1 <= min(shift(q,i,1)) and q[i] < A]
uniform = Fraction()
for k,i in contributors(q):
    J = eligible(k)
    if i in J:
        uniform += Fraction(mass(k),len(J)*mass(q))
        print('Source',k,'eligible planes',[j+1 for j in J],'maximizer',scores(k).index(max(scores(k)))+1)
assert uniform == 3
print('At',q,'uniform incoming mass / target mass:',uniform,'(allowed 2)')

incoming = {}
chosen = set()
exceptional = 0
for k in product(range(1,A+1),repeat=3):
    if not eligible(k):
        continue
    exceptional += 1
    s = scores(k)
    j = s.index(max(s))
    b = shift(k,j,-1)
    assert b not in chosen
    chosen.add(b)
    assert 7*energy(b)>=4*norm(b)
    # (R_g / R_max)^(128m), with common factors cancelled.
    common = gcd(*s)
    w = [(t//common)**(64*m) for t in s]
    D = sum(w)
    a = [shift(k,i,-1) for i in range(3)]
    H = prod(map(norm,a))
    assert 4*D*H <= 7*sum(w[i]*energy(t)*(H//norm(t)) for i,t in enumerate(a))
    for i,t in enumerate(a):
        assert mass(k)<=2*mass(t)
        incoming.setdefault(t,[]).append((w[i],D))
for t,L in incoming.items():
    num,den = 0,1
    for x,y in L:
        num,den = num*y+den*x,den*y
    assert num<=den
assert len(incoming[q]) == 3
print('Positive vectors:',A**m,'exceptional:',exceptional*A**2,'paper partners:',len(chosen)*A**2)
print('Weighted target capacities and outgoing influence bounds verified, including',len(incoming)*A**2,'targets.')
