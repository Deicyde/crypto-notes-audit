"""A query to the next width can undo an earlier error with all promises kept."""
from itertools import product

if not __debug__:
    raise SystemExit('Assertions must be enabled')

def table(k):
    x=[1]
    for _ in range(k//2):
        x=x+x+x+[-a for a in x]
    if k%2:
        x=x+x
    assert len(x)==1<<k
    return x,x

def yes(z):
    x,y=z
    n=len(x)
    v=y.copy()
    r=1
    while r<n:
        for i in range(0,n,2*r):
            for j in range(i,i+r):
                a,b=v[j],v[j+r]
                v[j],v[j+r]=a+b,a-b
        r*=2
    t=sum(a*b for a,b in zip(x,v))
    assert t>=0 and 25*t*t>=9*n**3
    return True

def ask(T,w):
    j=len(w)-1
    return T[j][int(w[0])][int(w[1:] or '0',2)]<0

def deciders(T,k):
    # Machine A on 1^k and machine B on 1^(k+1).
    first=ask(T,'0'*(k+2))
    second=not ask(T,'0'*((k+1)+1))
    return first,second

for k in range(16):
    current=table(k)
    later=table(k+1)
    neg=tuple([-a for a in x] for x in later)
    assert yes(current) and yes(later) and yes(neg)
    before={k:current,k+1:later}
    after={k:current,k+1:neg}
    assert deciders(before,k)==(False,True)
    assert deciders(after,k)==(True,False)
    length=k+2
    short=max(length,k+1)
    assert k+1<short
print('widths 0..15: two YES labels, errors (A,B) change from (1,0) to (0,1)')
for k in range(8):
    T=table(k)
    words=[''.join(w) for w in product('01',repeat=k+1)]
    assert len(words)==2*(1<<k)
    for i,word in enumerate(words):
        assert ask({k:T},word)==(T[i>>k][i%2**k]<0)
print('all 510 addresses at widths 0..7 matched')
for k in range(32):
    for s in range(65):
        cut=max(s,k+1)
        assert k<cut and all(j<cut for j in range(s))
        # No smaller bound covers both the target and every permitted dependency.
        assert cut-1==k or (cut-1)+1<=s
print('2,080 combinations of target width and query limit verified')
