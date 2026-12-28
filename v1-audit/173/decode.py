"""Recognize an ordered numeric clause without enumerating its ambient CNF."""
from math import isqrt
from itertools import product
from functools import lru_cache

def pair(x,y):
    return (x+y)**2+x+1

def pack(*xs):
    y=0
    for x in reversed(xs):
        y=pair(x,y)
    return y

@lru_cache(maxsize=4096)
def unpack(n):
    out=[]
    while n:
        s=isqrt(n-1)
        x=n-1-s*s
        if x>s or len(out)==6:
            raise ValueError
        out.append(x)
        n=s-x
    return tuple(out)

def within(d,a,y):
    # Saturate at y. Only the comparison is needed.
    t=0
    for _ in range(d+1):
        t=min(y,t+10*a*a+1+a)
        for _ in range(10):
            t=min(y,2*pair(t,t)+1)
    return y==t

def split(C,name,m,kind):
    j,*name_data=unpack(C[0]//2)
    if pack(*name_data)!=name:
        return False
    if C==(C[0],)*3:
        return (j==0 and C[0]%2==0) or (j==m and C[0]%2==1)
    return j<m and C==(2*pair(j,name)+1,kind(j),2*pair(j+1,name))

def hold(c,j,i,r,b):
    if i==0:
        return 2*pack(c[j]//2,r)+(b if c[j]%2 else 1-b)
    return 2*pack(*c,j,i,r)+b

def valid(d,a,C):
    try:
        return check(d,a,C)
    except (ValueError,IndexError):
        return False

@lru_cache(maxsize=4096)
def check(d,a,C):
    x,y,z=C
    A,B,D=(unpack(l//2) for l in C)
    sig=(len(A),len(B),len(D))
    if not a:
        return False
    if not d:
        if sig==(2,2,2):
            i,j=A
            if max(i,j)>=a or x%2:
                return False
            if C==(x,x,x):
                return i==j
            k=B[1]
            return k<a and y==2*pack(j,k) and z==2*pack(i,k)+1
        if sig in ((3,3,3),(3,2,3)):
            _,i,u=A
            return i<a and u==0 and split(C,pack(i,0),a,lambda j:2*pack(j,i)+1)
        return False
    R=10*a*a+1
    if sig==(3,3,3):
        t,r,w=A
        return t==0 and r<R and w<a and C==(2*pack(0,r,w)+int(r>0 and r%a==w),)*3
    if sig==(6,6,6):
        c=A[:3]
        r=A[-1]
        return (r<R and C==tuple(hold(c,j,a,r,1) for j in range(3))
                and valid(d-1,a,c))
    if sig not in ((5,5,5),(5,4,5),(4,4,4),(4,3,3),(4,2,6),(4,6,6)):
        return False
    name,i,r,s=A[-4:]
    if i>=a:
        return False
    tag=unpack(name)
    if len(tag)==1:
        if not within(d-1,a,tag[0]):
            return False
        src,dst=0,name
    elif len(tag)==4:
        c,j=tag[:3],tag[3]
        if j>2 or not valid(d-1,a,c):
            return False
        src,dst=pack(c[j]//2),pack(*c)
    else:
        return False
    def match(r,s):
        return pack(name,i,r,s)
    def table(k):
        return src if k==0 else dst if k==a else pack(name,k)
    if len(A)==5:
        direction,r=r,s
        return direction<2 and r<R and split(C,pack(name,i,direction,r),R,
            lambda u:2*(match(r,u) if direction else match(u,r))+1)
    if r>=R or s>=R or x%2:
        return False
    if sig==(4,4,4):
        return (y==z and not y%2 and B[:2]==A[:2] and max(B[2:])<R
                and ((r==B[2])!=(s==B[3])))
    if sig==(4,3,3):
        w=B[2]
        return (w<a and y==2*pack(table(i),r,w)+1-z%2
                and z==2*pack(table(i+1),s,w)+z%2)
    return (len(tag)==4 and y==hold(c,j,i,r,1-z%2)
            and z==hold(c,j,i+1,s,z%2))

def accepts(d,a,answer,oracle):
    if a==0:
        return answer==0
    try:
        C=unpack(answer)
    except ValueError:
        return False
    return (len(C)==3 and valid(d,a,C)
            and all(oracle(t//2)!=t%2 for t in C))

# Forward generation for differential tests. This part may enumerate ranges.
def pieces(name,L):
    yield (2*pair(0,name),)*3
    for j,l in enumerate(L):
        yield (2*pair(j,name)+1,l,2*pair(j+1,name))
    yield (2*pair(len(L),name)+1,)*3

def seed(a):
    for i in range(a):
        yield (2*pack(i,i),)*3
        yield from pieces(pack(i,0),[2*pack(j,i)+1 for j in range(a)])
        for j,k in product(range(a),repeat=2):
            yield (2*pack(i,j),2*pack(j,k),2*pack(i,k)+1)

def chains(a,name,src,dst):
    R=10*a*a+1
    tables=[src]+[pack(name,i) for i in range(1,a)]+[dst]
    for i,r,b in product(range(a),range(R),range(2)):
        L=[2*pack(name,i,*((r,s) if b else (s,r))) for s in range(R)]
        yield from pieces(pack(name,i,b,r),[t+1 for t in L])
        for h,h2 in product(L,repeat=2):
            if h!=h2:
                yield h,h2,h2
        for s,w in product(range(R),range(a)):
            yield (2*pack(name,i,r,s),2*pack(tables[i],r,w)+1-b,2*pack(tables[i+1],s,w)+b)

def linked(a,c,j):
    R=10*a*a+1
    name=pack(*c,j)
    yield from chains(a,name,pack(c[j]//2),pack(*c))
    for i,r,s,b in product(range(a),range(R),range(R),range(2)):
        l=(2*pack(c[j]//2,r)+(b if not c[j]%2 else 1-b) if i==0
           else 2*pack(*c,j,i,r)+1-b)
        yield 2*pack(name,i,r,s),l,2*pack(*c,j,i+1,s)+b

def trial():
    for a in range(1,6):
        allC=set(seed(a))
        assert all(valid(0,a,C) for C in allC)
        for C in allC:
            for bits in product(range(2),repeat=3):
                other=tuple(v^b for v,b in zip(C,bits))
                assert valid(0,a,other)==(other in allC)
        print("ordering",a,"clauses",len(allC),"sign tests",8*len(allC))
    for a in (1,2):
        R=10*a*a+1
        names=(0,3,9)
        prior=list(seed(a))
        selected=prior if a==1 else [prior[2]]
        allC=set()
        for r,w in product(range(R),range(a)):
            allC.add((2*pack(0,r,w)+int(r!=0 and w==r%a),)*3)
        for v in names if a==1 else names[:1]:
            allC.update(chains(a,pack(v),0,pack(v)))
        for c in selected:
            for j in range(3):
                allC.update(linked(a,c,j))
            for r in range(R):
                allC.add(tuple(2*pack(*c,j,a,r)+1 for j in range(3)))
        assert all(valid(1,a,C) for C in allC)
        sample=sorted(allC)[::max(1,len(allC)//2000)]
        for C in sample:
            for bits in product(range(2),repeat=3):
                other=tuple(v^b for v,b in zip(C,bits))
                # Sign flips preserve the embedded prior name.
                assert valid(1,a,other)==(other in allC)
        print("lift",a,"selected clauses",len(allC),"sign tests",8*len(sample))
        repeated=0
        for C in sample[:160]:
            F=tuple(2*pack(*C,j,a,0)+1 for j in range(3))
            n=pack(*F)
            assert accepts(2,a,n,lambda _:0) and not accepts(2,a,n,lambda _:1)
            assert not accepts(2,a,pack(*F,0),lambda _:0)
            repeated+=1
        print("second lift",a,"row clauses",repeated,"answer checks",3*repeated)
    assert accepts(2,0,0,lambda _:1) and not accepts(2,0,1,lambda _:0)
    bound=12
    for _ in range(10):
        bound=2*pair(bound,bound)+1
    for v in (bound,bound+1):
        C=next(chains(1,pack(v),0,pack(v)))
        assert valid(1,1,C)==(v==bound)
    print("a=1, largest padded name and successor checked, bound bits",bound.bit_length())

if __name__=='__main__':
    assert __debug__
    trial()
