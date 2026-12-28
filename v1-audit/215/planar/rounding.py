"""Check the signed rounding obstructions and alternative cycle maps exactly."""
from fractions import Fraction as F
from itertools import product


def first(k, e, strict=False):
    d = 1
    while True:
        b = (d*e.denominator - (not strict)) // e.numerator + 1
        if b < k*d:
            return d, b, 2*b+d
        d += 1


def check_cycle(k, x, b, d):
    delta = [v-u for u,v in zip(x,x[1:]+x[:1])]
    assert set(delta) == {b,-b-d} or set(delta) == {-b,b+d}
    assert sorted(sum(s*t>0 for t in delta) for s in (-1,1)) == [b,b+d]
    assert k*(b+d) > (k+1)*b


def theta(k):
    m = 2*k+1
    d,b,p = first(k,F(4,4*k-1),True)
    assert d == 5 and p == 10*k+3
    assert first(k,F(4,4*k-1)) == (4,4*k-1,8*k+2)
    assert F(d,b)==F(2,1)/(F(4*k+1,2)+F(1,10)-1)
    x = [(1+i*b)%p for i in range(p)]
    check_cycle(k,x,b,d)
    assert x[m]==0
    paths=[x[:m+1],x[m:]+[x[0]]]
    paths[1].reverse()
    steps=[-b-1]+[b,-b]*(k-1)+[b]
    for _ in range(7):
        z=[1]
        for t in steps:
            z.append(z[-1]+t)
        paths.append(z)
    lengths = [len(v)-1 for v in paths]
    cycles=[r+s for i,r in enumerate(lengths) for s in lengths[i+1:]]
    assert min(t for t in cycles if t%2)==4*k+1 and max(cycles)==p
    for z in paths:
        assert z[0]==1 and z[-1]==0
        assert all(b<=abs(u-v)<=b+d for u,v in zip(z,z[1:]))
        # All paths can also join cycle labels 0, 1.
        L=len(z)-1
        assert any((L-2*j)%m==1 for j in range(L+1))


def prism(k):
    m = 2*k+1
    d = m+4
    b = k*d-1
    p = m*d-2
    h = 2*d
    lam = 2*m-1
    r = [k+(i==1) for i in range(d)]
    s = [m-(i<=1) for i in range(d)]
    assert sum(s)==p and 4*(h-1)*b-d*((lam-2)*h+2)==4
    assert first(k,F(4*(h-1),(lam-2)*h+2))==(d,b,p)
    T = [r[i]*b+((i-2)%d) for i in range(d)]
    rim = []
    outgoing = []
    for i in range(d):
        j=(i+1)%d
        assert s[i]+r[i]+r[j]==lam
        radial=[b]*(r[i]-1)+[T[i]-(r[i]-1)*b]
        assert sum(radial)==T[i] and all(b<=v<=b+d for v in radial)
        # The same label path from each pole.
        assert (r[j]-r[i]-s[i]*(1 if s[i]==m else i*2-1))%m==0
        ups=k-(i==1)
        steps=[b+d]*ups+[-b]*(s[i]-ups)
        assert sum(steps)==T[j]-T[i]
        # Directed boundary around each face and oppositely on its mirror.
        assert T[i]+sum(steps)-T[j]==0
        outgoing.append(r[i]+ups-r[j]-(s[i]-ups))
        v=T[i]
        for t in steps:
            rim.append(v)
            v+=t
    assert outgoing==[-1]*d
    check_cycle(k,rim,b,d)

    # Minimum odd cut in the weighted prism by a two-vertex frontier.
    states=list(product(range(2),repeat=2))
    opt=sum(s)+2*sum(r)+1
    for start in states:
        dp={(start,0):0}
        for i in range(d):
            update={}
            for (a,odd),cost in dp.items():
                for z in (states if i+1<d else [start]):
                    c=s[i]*(a[0]!=a[1])+r[(i+1)%d]*sum(x!=y for x,y in zip(a,z))
                    key=z,(odd+c)%2
                    update[key]=min(update.get(key,opt),cost+c)
            dp=update
        opt=min(opt,dp.get((start,1),opt))
    assert opt==lam
    return h, d, p, opt


for k in range(1,65):
    theta(k)
    stats=prism(k)
    if k in (1,2,3,5,16,64):
        print('k',k,'theta circumference',10*k+3,'prism (h,d,c,minimum odd cut)',stats)


count=0
for k in range(1,13):
    for t in range(1,19):
        e=F(1,k)+F(t,47*k)
        d,b,p=first(k,e)
        assert d==int(-(-e//(k*e-1)))
        assert k*p>(2*k+1)*b and F(p-b,b)<=1+e
        # Every shorter cycle has too few descending steps for a negative sum.
        for L in range(3,p):
            a=int((L*(1+e))//(2+e))
            assert a*k<=(L-a)*(k+1)
        # Inside the circle of p residues, any independent set through 0
        # chooses at most one endpoint per pair.
        excluded={i for i in range(1,p) if b<=i<=p-b}
        pairs=[(i,(i-b)%p) for i in range(1,b)]
        points=[z for pair in pairs for z in pair]
        assert len(set(points))==len(points)
        assert set(points)==set(range(1,p))-excluded
        assert all(abs(i-j) in excluded for i,j in pairs)
        count+=1
print('Exact threshold comparison and circular clique certificates:',count)
