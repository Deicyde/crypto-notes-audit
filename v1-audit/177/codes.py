"""Count shift events and compare the two downstream budgets exactly."""
from itertools import product
from math import comb

if not __debug__:
    raise RuntimeError('assertions must be enabled')

def events(n, w):
    return sum(comb(n, i)*i*2**(i-1) for i in range(1, min(w,n)+1))

# Encode an actual event, determining I, C and the chosen u in C.
checked=0
for n in range(1,10):
    for w in range(1,n+1):
        seen=set()
        for tags in product(range(3),repeat=n):
            # 0 = outside I, 1 = in I outside C, 2 = in C
            chosen=[i for i,t in enumerate(tags) if t]
            if len(chosen)>w:
                continue
            for u in chosen:
                if tags[u]!=2:
                    continue
                word=[2*i+tags[i] for i in chosen if i!=u]
                word += [0]*(w-1-len(word))
                key=u,tuple(word)
                assert len(word)==w-1 and max(word,default=0)<=2*n
                assert key not in seen
                seen.add(key)
        assert len(seen)==events(n,w)<=n*(2*n+1)**(w-1)
        checked+=len(seen)
print('45 choices of N and w, injective codes checked',checked)

for w in range(4,513):
    ell=(w-1).bit_length()
    k=8*w*ell
    n=k+1
    N=1+(w+1)*n
    M=2**k
    limit=2**(w-3)
    den=w*(4*N+2)**w  # R=M/den
    bound=N*(2*N+1)**(w-1)
    if w<=24 or w in (127,128,129,160,255,256,257,511,512):
        assert events(N,w)<=bound
    assert 16*limit*w*bound<den
    # loss <= 1/(16*limit) + bound/den per node
    assert 4*den+64*limit*bound<=5*den
    assert 128*limit<=4**w
    if w>=160:
        assert den * 2**(k//2)<=M
    if w>=192:
        max_size=(32*w*ell)**10
        assert 180*max_size<=2**(w-4)
        B=2**(3*w*ell)
        assert 2**k<=B**3
        assert 180*max_size*B+1<=2**(k//2)
        assert max_size+2+2**(w-4)<=limit
print('standard widths 4..512, simultaneous row and column budgets passed')
print('score cutoff 160..512, coefficient and gate comparisons 192..512 passed')
