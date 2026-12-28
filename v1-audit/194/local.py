"""The degree-two test on the original complex, using rational coefficients."""
from fractions import Fraction as Q
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from sheets import u, v, prod, words, closure, ident, mul
if not __debug__: raise RuntimeError("Checks require assertions")

z=prod(u,v,u,v,u,v)
I=ident(8)
B=closure(I,[u,v])
i,j=next((i,j) for i in B for j in B if mul(i,i)==mul(j,j)==z
         and mul(i,j)==prod(z,j,i))
print("Quaternion generators", i,j,"with common square",z)

rep=[0,u[0],u[u[0]],2]
assert sorted(rep+[z[k] for k in rep])==list(range(8))
def lift(g):
    return [[Q(int(g[k]==h)-int(g[k]==z[h])) for k in rep]+[Q(0)]
            for h in rep]+[[Q(0)]*4+[Q(1)]]
def times(x,y):
    return [[sum(a*b for a,b in zip(row,col)) for col in zip(*y)] for row in x]
def reduce(x):
    x=[list(map(Q,r)) for r in x]
    r=0
    for c in range(len(x[0])):
        h=next((h for h in range(r,len(x)) if x[h][c]),None)
        if h is None: continue
        x[r],x[h]=x[h],x[r]
        x[r]=[a/x[r][c] for a in x[r]]
        for h in range(len(x)):
            if h!=r and x[h][c]:
                x[h]=[a-x[h][c]*b for a,b in zip(x[h],x[r])]
        r+=1
    return x,r
E=lift(I)
def inverse(x):
    y=reduce([a+b for a,b in zip(x,E)])[0]
    out=[r[5:] for r in y]
    assert times(x,out)==E
    return out
U,V=lift(u),lift(v)
A=[[-x for x in E[h]] for h in (1,0,2,3,4)]
T=[[1,1,0,0,0],E[2],E[3],E[4],[1,-1,0,0,0]]
p=dict(enumerate((A,times(inverse(U),A),U,V,T),1))
p.update({-k:inverse(x) for k,x in list(p.items())})
for k in range(1,6): print('abuvt'[k-1], [list(map(int,r)) for r in p[k]])
# D(xy)=D(x)+xD(y), D(g^-1)=-g^-1D(g). Each block has 5 input coordinates.
mat=[]
for word in words:
    cur=E
    rows=[[Q(0)]*25 for _ in range(5)]
    for g in word:
        nxt=times(cur,p[g])
        for h,row in enumerate(cur if g>0 else nxt):
            for k,x in enumerate(row):
                rows[h][5*(abs(g)-1)+k]+=x if g>0 else -x
        cur=nxt
    assert cur==E
    mat.extend(rows)
    if len(mat)>=20:
        r=reduce(mat)[1]
        print(len(mat)//5,"relators, rational derivation-constraint rank",r)
        assert r==17
print("Degree-two cellular cohomology dimension on L =",20-r)
