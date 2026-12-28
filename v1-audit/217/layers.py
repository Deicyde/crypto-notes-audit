"""Test the zero-substitution example, and exhaust the monotone five-bit case."""
from collections import defaultdict

def powers(n):
    return range(1<<n)

def level(n,t):
    return sum((x.bit_count()>=t)<<x for x in powers(n))

def monotone(n):
    if n==0:
        return [0,1]
    prev = monotone(n-1)
    return [lo | (hi << (1<<(n-1))) for lo in prev for hi in prev if lo & ~hi == 0]

def delta(f,x,i):
    return ((f >> x) ^ (f >> (x ^ (1<<i)))) & 1

def squares(n):
    for i in range(n):
        for j in range(n):
            if i==j: continue
            for x in powers(n):
                if not (x & ((1<<i)|(1<<j))):
                    yield i,j,x

def census():
    n=5
    M=monotone(n)
    constraints=list(squares(n))
    all_bits=(1<<len(constraints))-1
    signatures=defaultdict(list)
    for f in M:
        sig=0
        for a,(i,j,x) in enumerate(constraints):
            num=delta(f,x,j)+delta(f,x^(1<<i),j)
            if num==2: break
            sig |= num<<a
        else:
            signatures[sig].append(f)
    candidates=[(f,g) for key,fs in signatures.items() for f in fs
                for g in signatures.get(all_bits^key,[]) if f>g]
    print('5 bits:',len(M),'monotone functions,',len(M)*(len(M)+1)//2,
          'unordered pairs including repeats,',len(candidates),'surviving pair(s)')
    assert len(M)==7581 and candidates==[(level(5,2),level(5,4))]

def example(n):
    q=n//2
    gates=[level(n,2*r) for r in range(1,q+1)]
    substituted=level(n,1)
    for x in powers(n):
        scores=[(f>>x)&1 for f in gates]
        ans=x.bit_count()-2*sum(scores)
        assert ans==x.bit_count()%2
        assert ((substituted>>x)&1)==int(x.bit_count()>=1)
    for i in range(n):
        others=[1<<t for t in range(n) if t!=i]
        for r in range(1,q+1):
            x=sum(others[:2*r-1])
            assert [delta(f,x,i)-delta(f,0,i) for f in gates]==[int(r==s) for s in range(1,q+1)]
        assert delta(substituted,0,i)==1
        for x in powers(n):
            if x & (1<<i): continue
            assert sum(delta(f,x,i) for f in gates)==x.bit_count()%2
    checked=0
    for i,j,x in squares(n):
        raw=sum(delta(f,x,j)+delta(f,x|(1<<i),j) for f in gates)
        assert raw==1
        checked+=1
    print('n',n,'real first layer',q,'zero-substitution count',q+1,
          'wires',q*n+n+q,'ordered squares',checked)
census()
for n in [4,5,6,7,8,9,10]:
    example(n)
