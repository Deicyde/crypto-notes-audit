"""Finite checks for the derivative-output obstruction and the family repair."""
from collections import Counter
from itertools import product, combinations
from random import Random

def rank(vectors):
    basis = {}
    for row in vectors:
        while row:
            i = row.bit_length() - 1
            if i not in basis:
                basis[i] = row
                break
            row ^= basis[i]
    return len(basis)

def derivative(x, masks):
    # One ordinary derivative on each selected coordinate of each section.
    if not masks:
        return x
    tail = derivative(tuple(i//2 for i in x), masks[1:])
    if tail is None:
        return None
    if any(d and i%2 == 0 for i,d in zip(x,masks[0])):
        return None
    return tuple(2*j + i%2 - d for i,j,d in zip(x,tail,masks[0]))

def check(b,q,I,J):
    N = 1 << b
    masks = list(product(range(2),repeat=q))
    conv = None
    all_rows = []
    for m in product(masks,repeat=b):
        c = tuple(sum(r[i]<<s for s,r in enumerate(m)) for i in range(q))
        rows = Counter()
        for i,x in enumerate(I):
            d = derivative(x,m)
            expected = all((a & t) == t for a,t in zip(x,c))
            assert (d is not None) == expected
            if d is None:
                continue
            assert d == tuple(a-t for a,t in zip(x,c))
            for j,y in enumerate(J):
                e = tuple(t+z for t,z in zip(d,y))
                rows[e] |= 1 << (i*len(J)+j)
        if not any(c):
            conv = len(rows)
        if c in I:
            for j,y in enumerate(J):
                v = rows[y]
                lead = I.index(c)*len(J)+j
                assert v & (1<<lead)
                left = v ^ (1<<lead)
                while left:
                    i = (left.bit_length()-1)//len(J)
                    assert sum(I[i]) > sum(c)
                    left &= left-1
        all_rows.extend(rows.values())
    full = rank(all_rows)
    assert full == len(I)*len(J)
    energy = (N*(2*N*N+1)//3)**q
    assert conv * energy >= full**2
    print("b",b,"q",q,"sizes",len(I),len(J),"ordinary rank",conv,"all orders",full)

cases = 0
for n in range(1,16):
    for q in range(1,8):
        for k in range(1,7):
            if n*q < 2:
                continue
            # Also test parameters exceeding the cutoff by one.
            for Q in (q,2*2**n*(2**k*k),2*2**n*(2**k*k)+1):
                l=n*Q//2
                L=(n+2)*n*(Q//k)+1
                if Q>2*2**n*(2**k*k):
                    assert 2**k < L and 2*l < L*k and 2*l < L*L
                cases += 1
print("integer comparisons",cases)
l=2**100
b=100**2
q=(2*l+b-1)//b
r=(q-1).bit_length()
L=130*b*(b+r+1)*(r+1)
assert L**2 <= 2*l <= b*q
print("paper l",l,"b",b,"q",q,"ceil log q",r,"log gamma",L)
for b,q in ((1,3),(2,2),(3,2),(2,3)):
    box = list(product(range(2**b),repeat=q))
    check(b,q,box,box)
    check(b,q,box[::2],box[1::3])

# A single shared binary matrix suffices to draw all the supports.
# Use multiplication by a in F_4 or F_8 to generate distinct labels.
def times(a,b,k,modulus):
    z=0
    for _ in range(k):
        if b&1:
            z ^= a
        b >>= 1
        a <<= 1
        if a>>k:
            a ^= modulus
    return z

for k,f in ((2,0b111),(3,0b1011)):
    d=64*k+1
    rng=Random(161+k)
    cols=[rng.getrandbits(d) for _ in range(2*k)]
    code=[0]
    for col in cols:
        code += [v^col for v in code]
    worst=min((v & ~u).bit_count() for v in code[1:] for u in code if u!=v)
    assert len(set(code))==len(code) and worst>4*k
    labels=set()
    for a in range(1<<k):
        supports=[]
        for x in range(1<<k):
            z=x|(times(a,x,k,f)<<k)
            if x:
                assert z not in labels
                labels.add(z)
            supports.append(code[z])
        for j in range(k):
            for A in combinations(range(d),j):
                mask=sum(1<<i for i in A)
                assert sum(v&mask==mask for v in supports)%2==0
    print("families",1<<k,"coordinates",d,"minimum directed distance",worst,"parity verified")
