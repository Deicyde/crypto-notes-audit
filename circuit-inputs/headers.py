"""Exact header counts and bit permutation checks without allocating a doubly exponential input."""
from itertools import product
from math import comb

def count(h):
    return sum(h//a-15 for a in range(1,h//16+1))

def run():
    assert count(15)==0 and count(16)==1
    for h in range(16,2049):
        direct=sum(h//(j+15) for j in range(1,h-14))
        assert count(h)==direct and count(h+1)<=2*direct
    for h in [16,32,48,64,128,256,1024]:
        hs=[(a,j) for a in range(1,h//16+1) for j in range(1,h//a-14)]
        assert len(hs)==count(h) and len(hs)==len(set(hs))
        m=2**(h+2)
        for a,j in hs:
            b=2**(a*(15+j))
            log_word=7+a+a*(15+j)
            assert 4*b<=m and 1+b+log_word<m
            assert 3*b>=1+b
            assert a.bit_length()<=m and j.bit_length()<=m
        print(f'H={h}: {len(hs)} valid headers (checked at the first admissible bit length for H)')
    for p in range(1,17):
        a1,a2=1,1+(1<<p)
        j1,j2=1+(16<<p),1
        assert (a1^a2).bit_count()+(j1^j2).bit_count()==2
        b_log=a1*(15+j1)
        assert b_log==a2*(15+j2)
        assert b_log+7+a1+(1<<p)==b_log+7+a2
        # At the first possible m=4b, log2(block bits)=b+1+7+a+log2 b.
        assert 8+a2+b_log<3*(1<<b_log)
    print('Two-bit header pairs p=1..16: same block size, word ratio 2^(2^p), full blocks fit')
    # Verify flat addressing, including block boundaries, on reduced examples.
    for W in (2,4,8,16):
        for w in (1,3,7):
            for ratio in (2,4,8,16):
                N=2*W*w*ratio
                X=[(i//w)%2 for i in range(N)]
                keys=[(i%W)^1 for i in range(N//w)]
                def sort(width):
                    out=[]
                    for start in range(0,N//width,W):
                        order=sorted(range(start,start+W),key=lambda i:keys[i])
                        for i in order:out.extend(X[i*width:i*width+width])
                    return out
                assert sort(w)==[1-x for x in X] and sort(w*ratio)==X
    print('48 reduced layouts: every sorted output bit flips')
    for n in range(1,8):
        # For each tested permutation the distribution is uniform because X is uniform.
        for sh in range(n):
            zeros=odd=0
            for x in product((0,1),repeat=n):
                y=x[sh:]+x[:sh]
                zeros+=not any(y)
                odd+=sum(sum(a*b for a,b in zip(y,z))%2 for z in product((0,1),repeat=n))
            assert zeros==1 and 2*odd==2**n*(2**n-1)
    print('28 permutations: all-zero and inner-product counts verified')
    # Exact volume inequality (no evaluation of binary entropy).
    for n in (8,16,32,64,256,1024):
        for r in range(1,n//4+1):
            ball=sum(comb(n,j) for j in range(r+1))
            assert ball*r**r*(n-r)**(n-r)<=n**n
    print('Hamming ball bounds checked through 1024 bits')

if __name__=='__main__':run()
