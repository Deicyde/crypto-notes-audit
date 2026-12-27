"""An explicit action on eight points and checks of both vertex groups."""
from itertools import permutations, product
from math import factorial

def mul(g,h):
    return tuple(g[i] for i in h)

def inv(g):
    return tuple(g.index(i) for i in range(len(g)))

def power(g,n):
    a=one
    for _ in range(n):
        a=mul(a,g)
    return a

def generated(*generators):
    seen={one}
    todo=[one]
    while todo:
        x=todo.pop()
        for g in generators:
            y=mul(g,x)
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return seen

def even(g):
    return sum(x>y for i,x in enumerate(g) for y in g[i+1:])%2==0

points=list(product(range(3),repeat=2))[1:]
one=tuple(range(8))
u=tuple(points.index(((x+y)%3,y)) for x,y in points)
v=tuple(points.index((x,(y-x)%3)) for x,y in points)
z=power(mul(u,v),3)
Ainv=[g for g in permutations(one) if all(i!=j for i,j in enumerate(g))
      and power(g,2)==one and mul(g,u)==mul(inv(u),g)]
assert len(Ainv)==3
a=Ainv[0]
b=mul(inv(u),a)
assert mul(mul(a,b),a)==mul(mul(b,a),b)
assert mul(mul(u,v),u)==mul(mul(v,u),v)
assert mul(a,inv(b))==u and power(a,2)==one and a!=one
A,B=generated(a,b),generated(u,v)
assert (len(A),len(B),len(A&B))==(6,24,3)
assert [g for g in B if g!=one and power(g,2)==one]==[z]
conjugators=[t for t in permutations(one) if mul(t,a)==mul(z,t)]
assert len(conjugators)==384
for t in conjugators:
    if not even(t):
        continue
    H=generated(a,b,u,v,t)
    if len(H)==factorial(8)//2:
        break
else:
    raise AssertionError('no alternating quotient found')
assert all(even(g) for g in H)
assert mul(mul(t,a),inv(t))==z
for name,g in zip('abuvtz',(a,b,u,v,t,z)):
    print(name,*g)
print('Orders of A, B, intersection, image:',len(A),len(B),len(A&B),len(H))
print('Only nonidentity involution of B is z:',z!=one and power(z,2)==one)
print('Every generator is even:',all(even(g) for g in (a,b,u,v,t)))

# Direct checks of the four-relator model and of all other deletions.
def models(a,b,u,v,t):
    return (mul(mul(a,b),a)==mul(mul(b,a),b),
            mul(mul(u,v),u)==mul(mul(v,u),v),
            u==mul(a,inv(b)),
            mul(mul(t,a),inv(t))==power(mul(u,v),3),
            power(a,2)==one)

one=tuple(range(5))
a,b,u,t=(1,2,3,4,0),(2,0,4,1,3),(2,4,1,0,3),(0,2,1,4,3)
v=u
assert models(a,b,u,v,t)==(True,True,True,True,False)
assert power(a,5)==one and all(even(g) for g in (a,b,u,v,t))
assert len(generated(a,b,u,v,t))==60
print("Omit r5: image A5, a has order 5")
one=(0,1)
for i in range(4):
    witnesses=[bits for bits in product(range(2),repeat=4)
               if models(*[(one,(1,0))[j] for j in bits],one)==tuple(k!=i for k in range(5))]
    assert len(witnesses)==1
    print("Omit r%d: bits a,b,u,v,t"%(i+1),*witnesses[0],0)

# Any action on fewer than eight points extends to seven with fixed points.
# The braid relations and a^2=1 force u^3=1, giving three cycle types.
one=tuple(range(7))
counts=[]
for u in [one,(1,2,0,3,4,5,6),(1,2,0,4,5,3,6)]:
    hits=0
    for v in permutations(one):
        if mul(mul(u,v),u)==mul(mul(v,u),v):
            hits+=1
            assert power(mul(u,v),3)==one
    counts.append(hits)
print("Braid partners in S7 for each u type:",*counts,". All give z=1.")
