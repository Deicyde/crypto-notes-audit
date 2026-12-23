"""Check weights, marginals and the operational test with rational arithmetic."""
from fractions import Fraction as Q
from itertools import product

def matmul(a,b):
    cols=list(zip(*b))
    return [[sum(x*y for x,y in zip(row,col)) for col in cols] for row in a]

def plus(a,b):
    return [[x+y for x,y in zip(u,v)] for u,v in zip(a,b)]

def scale(a,c):return [[x*c for x in u] for u in a]
def trace(a):return sum(row[i] for i,row in enumerate(a))

def direct(m,t):
    d=2**m
    inds=list(product(range(d),repeat=2))
    n=len(inds)
    eye=[[int(i==j) for j in range(n)] for i in range(n)]
    def amp(b,x,i):return int(x==i) if b==0 else (-1)**((x&i).bit_count())
    def entry(b,x,i,j):return Q(amp(b,x,i)*amp(b,x,j),d**b)
    bases=list(product(range(2),range(d)))
    pure={(b,x):[[entry(b,x,i,j) for j in range(d)] for i in range(d)] for b,x in bases}
    # Given classical labels, glue t systems and trace out the two label registers.
    Z=[[0]*n for i in range(n)]
    X=[[0]*n for i in range(n)]
    joint=[[0]*n for i in range(n)]
    wrong=total=0
    for a in bases:
        for b in bases:
            overlap=trace(matmul(pure[a],pure[b]))
            weight=overlap**t
            if not weight:continue
            total+=weight
            if a[0]!=b[0]:wrong+=weight
            tensor=[[pure[a][i][j]*pure[b][k][l] for j,l in inds] for i,k in inds]
            if a==b:
                if a[0]:X=plus(X,tensor)
                else:Z=plus(Z,tensor)
            joint=plus(joint,scale(tensor,weight))
    q=Q(1,1+d**(t-1))
    assert wrong/total==q
    rho=scale(joint,1/total)
    ideal=scale(plus(X,Z),Q(1,2*d))
    assert rho==plus(scale(ideal,1-q),scale(eye,q/n))
    both=matmul(X,Z)
    assert both==matmul(Z,X) and trace(both)==1
    assert matmul(Z,Z)==Z and matmul(X,X)==X
    outside=plus(eye,plus(both,scale(plus(X,Z),-1)))
    assert matmul(outside,outside)==outside and trace(outside)==(d-1)**2
    assert trace(matmul(ideal,outside))==0
    gap=q*Q((d-1)**2,d*d)
    assert trace(matmul(rho,outside))==gap
    assert trace(rho)==trace(ideal)==1
    if d==2:
        v=(0,1,-1,0)
        assert outside==[[Q(x*y,2) for x in v] for y in v]
        # Exact eigenvalues from the simultaneous projectors.
        if t==2:
            assert [(1-q)*x+q/4 for x in (Q(1,2),Q(1,4),Q(1,4),Q(0))]==[Q(5,12),Q(1,4),Q(1,4),Q(1,12)]
    print(f'm={m}, t={t}: wrong labels {q}, exact trace distance {gap}')

if __name__=='__main__':
    for m,t in [(1,1),(1,2),(1,3),(2,2),(2,4),(3,2)]:direct(m,t)
    assert (1-Q(1,12))**100<Q(1,6000)
    print('m=1, t=2, 100 independent glues: distinguishability > 5999/6000')
