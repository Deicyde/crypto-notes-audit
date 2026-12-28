"""Four batches. The toy run uses a fixed seed and a short third batch."""
from math import ceil, exp, lgamma, log, log1p, sqrt
from random import Random
from adaptive import example, Trace, ones

def batches(I):
    m,h = I.dimension,I.h
    k = m//(16*h)
    j = 3*k//4
    p = 0.40  # Small demonstration only
    rec = []
    def batch(Q):
        Q = list(Q)
        answers = []
        for v in Q:
            seq = tuple(int(i in v) for i in range(m))
            r = Trace(I,seq)
            rec.append((seq,r.history,r.target))
            answers.append((r.history,ones(r.target),r.extra))
        return answers
    _,B,_ = batch([set()])[0]
    _,Y,_ = batch([B])[0]
    rng = Random(1)
    E = sorted(Y-B)
    probes = [Y^{x for x in E if rng.random()<p} for _ in range(2048)]
    markers = {}
    for hist,target,_ in batch(probes):
        for a in [j-1,j]:
            if hist == '00'*(a-1)+'010':
                markers[a] = target
    S = markers[j]
    base = (S-markers[j-1]) | set(sorted(Y-S)[:h-1])
    inputs = sorted(set(range(m))-Y)
    bits = {}
    for x,(hist,target,bit) in zip(inputs,batch([base|{x} for x in inputs])):
        assert hist == '00'*(j-1)+'010' and target == S
        bits[x]=bit
    return rec,bits

I,node,top,seed = example(1,8,2)
ref,bits=batches(I)
q=I.dimension//(16*I.h*4)
for i in range(q):
    A,C = top.blocks[2*q+i],top.blocks[3*q+i]
    pool=lambda g: [r for r,x in enumerate(g) if not top.string[x]][:4*I.h]
    for a,c in zip(pool(A),pool(C)):
        A[a],C[c]=C[c],A[a]
other,after=batches(I)
assert ref==other and sum(after[x]!=b for x,b in bits.items())==I.dimension//8
print('4 rounds, m',I.dimension,'queries',len(ref),'same printed transcript, changed terminal bits',I.dimension//8)

# Illustrative central-count exponents for the sequential parameter choices.
# Only the proof, not this floating-point table, treats random block counts.
for N in [32,64,128,256,512,1024]:
    A=N*log(2)
    h=ceil(4*(3*A+2*((N*N+1)*log(2)+log1p(exp(-(N*N+1)*log(2))))))
    p=1/4+3/8*sqrt(A/h)
    u=4*h*p
    lower=(u-h)**2/(2*u*A)
    r=4*h
    a=h-1
    mass=lgamma(r+1)-lgamma(a+1)-lgamma(r-a+1)+a*log(p)+(r-a)*log1p(-p)
    assert lower>1 and -mass<2*A
    print('log2 n',N,'Chernoff exponent %.6f, single mass exponent %.6f'%(lower,-mass/A))
