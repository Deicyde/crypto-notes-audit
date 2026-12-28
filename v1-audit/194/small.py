"""Check the local stabilizer assumptions in the height-zero subgroup argument."""
from itertools import product
from fractions import Fraction as F


def mul(x, y):
    a,b,c,d = x
    w,r,s,t = y
    return ((a*w+b*s)%3, (a*r+b*t)%3, (c*w+d*s)%3, (c*r+d*t)%3)


I = (1,0,0,1)
z = (2,0,0,2)
B = {x for x in product(range(3),repeat=4) if (x[0]*x[3]-x[1]*x[2])%3==1}
assert len(B)==24 and {x for x in B if mul(x,x)==I} == {I,z}
assert all(mul(z,x)==mul(x,z) for x in B)


def close(S):
    while True:
        T = S | frozenset(mul(x,y) for x in S for y in S)
        if T==S:
            return S
        S = T


groups = {frozenset([I])}
todo = list(groups)
while todo:
    H = todo.pop()
    for g in B-H:
        K = close(H | {g})
        if K not in groups:
            groups.add(K)
            todo.append(K)
orders = sorted(set(map(len,groups)))
print("SL2(3) subgroup orders and counts:", [(s,sum(len(H)==s for H in groups)) for s in orders])
for H in groups:
    if H==B or len(H)%3:
        continue
    assert len(H) in (3,6)
    cube = {x:mul(x,mul(x,x)) for x in H}
    assert all(cube[mul(x,y)]==mul(cube[x],cube[y]) for x in H for y in H)
    assert all(cube[x]==I for x in H if mul(x,mul(x,x))==I)
    assert set(cube.values()) == H & {I,z}
    if z in H:
        assert cube[z]==z
print("All proper stabilizers admit the required cut.")
assert F(1,2)-F(1,6)+F(1,3)-F(1,24)==F(5,8)
assert F(1,3)-F(1,24)-F(1,8)==F(1,6)
for r in [1,2,3,4,8,16]:
    neg = (r-1)*F(1,2)+r*F(1,3)-r*(F(1,6)+F(1,24))
    assert neg == F(5*r,8)-F(1,2)
    print(f"Depth {3*r}: minimum -chi = {neg}, generator lower bound {(5*r+11)//8}")

# The two-generator witness in the first pair of vertex groups.
u = (1,1,0,1)
v = (1,0,2,1)
conj = mul(mul(mul(v,v),mul(u,u)),v)
assert mul(mul(v,v),v)==mul(mul(u,u),u)==I
assert conj==(2,2,1,0) and conj not in {I,u,mul(u,u)}
assert close(frozenset([I,u,conj]))==B
print("u and v^-1 u^-1 v generate all 24 matrices.")
