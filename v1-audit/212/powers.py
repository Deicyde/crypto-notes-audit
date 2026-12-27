"""Exact homogeneous matrices over F2[x,y], using sparse columns.
A term (i,a) in degree d denotes row i with monomial x^a y^(d-a).
"""
from itertools import product
from math import prod

if not __debug__:
    raise RuntimeError('Run with assertions enabled')

dims = (6,6,4,5,2)
states = list(product(*(range(n) for n in dims)))
row = {s:i for i,s in enumerate(states)}
r = prod(dims)
identity = tuple(frozenset(((i,0),)) for i in range(r))

def step(position, word, twist=False):
    ans = []
    for s in states:
        t = list(s)
        t[position] = (s[position] + 1) % dims[position]
        a = int(word[s[position]] == 'x')
        # Multiply the basis vector 1 or w by w^s[0] in F2[w]/(w^2+w+1).
        power = (s[-1] + (s[0] if twist else 0)) % 3
        col = set()
        for t[-1] in ((power,) if power < 2 else (0,1)):
            col.add((row[tuple(t)],a))
        ans.append(frozenset(col))
    return tuple(ans)

def mul(A,B):
    result = []
    for b in B:
        col = set()
        for i,u in b:
            for j,v in A[i]:
                item = (j,u+v)
                if item in col:
                    col.remove(item)
                else:
                    col.add(item)
        result.append(frozenset(col))
    return tuple(result)

def mpow(A,d):
    res = identity
    for _ in range(d):
        res = mul(res,A)
    return res

def rank(columns):
    pivots = {}
    for x in columns:
        while x:
            j = x.bit_length()-1
            if j not in pivots:
                pivots[j] = x
                break
            x ^= pivots[j]
    return len(pivots)

U, V = step(0,'xxxxxx'), step(1,'yyyyyy',True)
Y = (tuple(a ^ b for a,b in zip(U,V)), step(2,'xxyy'), step(3,'xxxxy'))
degrees = [6,4,5]
forms = [(0,6),(2,),(4,)]
assert mul(U,V) != mul(V,U)
assert all(mul(A,B)==mul(B,A) for A,B in product(Y, repeat=2))
powers = [mpow(A,d) for A,d in zip(Y,degrees)]
for A,f in zip(powers,forms):
    assert all(col == {(i,a) for a in f} for i,col in enumerate(A))
print(r,'by',r,'over F2: all pairs commute and all three power identities hold')
print('degree raw truncated scalar matrix normalized')
alive = True
for e in range(10):
    raw = sum((-1)**sum(mask) * max(0,e+1-sum(d*b for d,b in zip(degrees,mask)))
              for mask in product((0,1), repeat=3))
    alive &= raw > 0
    bound = raw if alive else 0
    scalar = e+1-rank(sum(1 << (a+b) for a in f)
                      for f,d in zip(forms,degrees) for b in range(e-d+1))
    quotient = r*(e+1)-rank(sum(1 << ((a+b)*r+i) for i,a in col)
                           for A,d in zip(powers,degrees) for b in range(e-d+1)
                           for col in A)
    assert quotient == scalar*r and scalar >= bound
    if e==6:
        assert (raw,scalar,quotient)==(1,2,2880)
    print(e,raw,bound,scalar,quotient,quotient//r)
