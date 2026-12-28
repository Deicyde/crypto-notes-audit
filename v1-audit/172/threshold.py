"""Independent gate constructions and checks for Note 172. Python 3.10+."""
from fractions import Fraction
from random import Random

def ceiling(a,b):
    return (a+b-1)//b

def budget(n,k,b):
    m,p=1<<k,1<<(n-k)
    l=ceiling(m,b)
    return n+2*m+2*p+l*(1<<b)+p*(l+1)

def build(n,k,b,f):
    """Row number is x * P + y. Each wire is an integer address."""
    m,p=1<<k,1<<(n-k)
    gates=[]
    def gate(op,i,j=0):
        a=n+2+len(gates)
        assert 0<=i<a and 0<=j<a
        gates.append((op,i,j))
        return a
    def minterms(indices):
        layer=[1]
        for i in indices:
            pos=2+i
            neg=gate('not',pos)
            layer=[gate('and',u,v) for u in layer for v in (neg,pos)]
        return layer
    xs=minterms(range(k))
    ys=minterms(range(k,n))
    blocks=[]
    for i in range(0,m,b):
        terms=[0]
        for a in xs[i:i+b]:
            terms=terms+[gate('or',v,a) for v in terms]
        blocks.append(terms)
    out=None
    for y,selector in enumerate(ys):
        chosen=[]
        for j,block in enumerate(blocks):
            mask=sum(((f>>(x*p+y))&1)<<(x-j*b) for x in range(j*b,min(m,(j+1)*b)))
            chosen.append(block[mask])
        z=chosen[0]
        for a in chosen[1:]:
            z=gate('or',z,a)
        z=gate('and',selector,z)
        out=z if out is None else gate('or',out,z)
    assert out==n+1+len(gates)
    assert len(gates)<=budget(n,k,b)
    return gates

def semantics(n,gates):
    """Evaluate all input rows together."""
    mask=(1<<(1<<n))-1
    wires=[0,mask]+[sum(((row>>(n-i-1))&1)<<row for row in range(1<<n)) for i in range(n)]
    for op,i,j in gates:
        x,y=wires[i],wires[j]
        wires.append({'not':mask^x,'or':x|y,'and':x&y}[op])
    return wires[-1]

def reencode(n,gates):
    """Preorder traversal, pad discarded gates, then decode independently."""
    seen={}
    code=[]
    def visit(i):
        if i<n+2 or i in seen:
            code.append((0,i if i<n+2 else n+2+seen[i]))
            return
        seen[i]=len(seen)
        op,x,y=gates[i-n-2]
        code.append((1,op))
        visit(x)
        visit(y)
    visit(n+1+len(gates))
    trim=len(gates)-len(seen)
    if trim:
        # Repeat the last wire while keeping exactly the desired gate count.
        reachable=[gates[t-n-2] for t in sorted(seen)]
        mapping={v:n+2+i for i,v in enumerate(sorted(seen))}
        compact=[(op,mapping.get(x,x),mapping.get(y,y)) for op,x,y in reachable]
        for _ in range(trim):
            last=n+1+len(compact)
            compact.append(('and',last,last))
        return reencode(n,compact)
    t=len(gates)
    assert len(code)==2*t+1 and sum(m for m,v in code)==t
    out=[]
    ids=[]
    def read():
        m,v=next(stream)
        if m==0:
            assert 0<=v<n+2+t
            if v<n+2:
                return v
            old=ids[v-n-2]
            assert old is not None
            return old
        slot=len(ids)
        ids.append(None)
        x,y=read(),read()
        out.append((v,x,y))
        ids[slot]=n+1+len(out)
        return ids[slot]
    stream=iter(code)
    assert read()==n+1+t and next(stream,None) is None
    return out

rng=Random(172)
for n,k,b in [(3,2,3),(4,2,2),(6,4,5),(8,5,3),(10,6,4)]:
    count=256 if n==3 else 40
    maxsize=0
    for j in range(count):
        f=j if n==3 else rng.getrandbits(1<<n)
        g=build(n,k,b,f)
        assert semantics(n,g)==f==semantics(n,reencode(n,g))
        maxsize=max(maxsize,len(g))
    print(n,'bits,',count,'tables, max gates',maxsize,'budget',budget(n,k,b))
for n in range(64,4097):
    k=(n*n-1).bit_length()
    b=n-2*k
    assert 32*b>=19*n and 1<<k>=n*n
    s=(1<<n)//n
    assert s+n+2<=1<<(n-5)
    assert (2*s+1)+2*s+(s+1)*(n-5)<= (1<<n)-Fraction(1<<n,2*n)
    u=budget(n,k,b)
    assert u*n<2<<n
    if n in (64,128,256,512,1024,4096):
        print(n,'bits, upper gate budget divided by 2^n/n',round(float(Fraction(u*n,1<<n)),6))
print('Integer bounds verified for all 4033 lengths from 64 through 4096')
