"""Exact small decompositions, row balancing, and large-size inequalities."""
from itertools import product
from math import isqrt
from random import Random

def rank(rows):
    piv = {}
    for x in rows:
        while x:
            k=x.bit_length()
            if k not in piv:
                piv[k]=x
                break
            x ^= piv[k]
    return len(piv)

def test(n,r):
    # s=1, so the sparse parts are all partial permutation matrices.
    sparse=[]
    for rows in product([0]+[1 << i for i in range(n)], repeat=n):
        if sum(bool(x) for x in rows)==len(set(rows)-{0}):
            sparse.append(sum(x<<(n*i) for i,x in enumerate(rows)))
    D=bytearray(2**(n*n))
    for x in range(len(D)):
        if rank([(x>>(n*i))&((1<<n)-1) for i in range(n)])<=r:
            for z in sparse:
                D[x ^ z]=1
    if 0 not in D:
        assert (n,r)==(4,2)
        print("n 4 r 2 s 1, every counter decomposable")
        return
    first=D.index(0)
    assert first>=2**(n*r) and D[-1] and D[-(2**(n*(r-1))):].count(0)==0
    print('n',n,'r',r,'s 1, first failure',first,'decomposable',sum(D),
          'decomposable after failure',sum(D)-first)

def balance():
    # Over F2, block syndromes are XORs of indices of set bits.
    rng=Random(157)
    n,s,b,g=1024,64,64,5
    m=b*g+3
    r=m-(g-1)*6
    X=[rng.getrandbits(n) for _ in range(m)]
    for case in [X,[X[i%b] for i in range(m)],[0]*m]:
        Y=case[:]
        for j in range(n):
            target=rng.randrange(b)
            for block in range(g):
                base=b*block
                z=0
                for i in range(b):
                    if Y[base+i]>>j & 1:
                        z ^= i
                if z!=target:
                    Y[base+(z^target)] ^= 1<<j
        E=[a^b for a,b in zip(Y,case)]
        peak=max(e.bit_count() for e in E)
        assert peak<=s and g<=s and rank(Y)<=r
        print('corrected rank',rank(Y),'cap',r,'max row edits',peak,'cap',s)

def large(v,r,s,q):
    n=2**v
    d,B=0,1
    while B*s<4*n:
        d+=1
        B*=q
    G=r//B
    L=r+(G-1)*d
    bits=v+(q-1).bit_length()
    U=r+(n+2*r*s*bits+1+n-r-1)//(n-r)
    assert n>=8*r and G>=2 and s>2*v and G<=s and r<L<U<=2*r
    assert (U-r)*(n-r)>n+U*s*bits
    # K! >= (K/e)^K >= 2^(K*(floor(log2 K)-2)).
    K=(n-r)//s
    extra=s*s*K*(K.bit_length()-3)
    assert 10*(extra-n*(U-r))>n*s*v
    print('log order',v,'q',q,'bit lengths of L-r, U-r',
          (L-r).bit_length(),(U-r).bit_length())

test(3,1)
test(4,1)
test(4,2)
balance()
for v in (990,3300,9900):
    for q in (4,9,25):
        large(v,2**v//(4*q),2**(v//33),q)
    for q in (2,3,5):
        a=v-min(4*(isqrt(v)+1),(v+2)//3)
        large(v,2**a,2**(a//2),q)
