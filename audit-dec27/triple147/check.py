"""Finite cross-checks. Requires only the Python standard library."""
from itertools import product, combinations_with_replacement
from math import prod
from fractions import Fraction

def mono(n):
    if not n:
        return [0,1]
    half=mono(n-1)
    return [x+(y<<(1<<(n-1))) for x in half for y in half if x & y == x]

# A sign pattern up to complement is one of 000, 100, 010 or 001.
# Permuting gates and complementing outputs induces all 24 permutations.
def small():
    n=4
    edges=[(1<<x)|(1<<(x|1<<i)) for x in range(16) for i in range(n) if not x>>i&1]
    reps=[(0,0,0,4),(0,0,1,3),(0,0,2,2),(0,1,1,2),(1,1,1,1)]
    def missing(f,mask):
        g=sum(((f>>(x^mask))&1)<<x for x in range(16))
        return sum(1<<j for j,e in enumerate(edges) if g&e in (0,e))
    table=mono(n)
    assert len(table)==168
    for sizes,expect in zip(reps,[4,2,4,2,4]):
        group=[j for j,s in enumerate(sizes) for _ in range(s)]
        masks=[sum(1<<i for i,c in enumerate(group) if c==j) for j in (1,2,3)]
        a,b,c=[[missing(f,m) for f in table] for m in masks]
        best=min((x&y&z).bit_count() for x in a for y in b for z in c)
        assert best==expect
        print('four bits',sizes,len(table)**3,'triples, fewest common edges',best)

def factor(w):
    return 4**(w//3)*(w%3+1)

def sharper(w):
    if w>=4 and w%3==1:
        return Fraction(15,2)*4**((w-4)//3)
    return factor(w)

def at_most(s,d,bound=factor):
    # The output is alone. Each lower width may be zero.
    return max((2*prod(map(bound,widths)),widths)
               for widths in combinations_with_replacement(range(s),d-1) if sum(widths)<s)

def mixed(n,digits):
    places=[prod(digits[i+1:]) for i in range(len(digits))]
    for k in range(n+1):
        ones=[]
        for b,p in zip(digits,places):
            left=k-sum(ones)
            assert 0<=left<b*p
            ones.extend(p*int(left>=i*p) for i in range(1,b))
        assert ones[-1]==k%2

def layers():
    for s in range(4,15):
        target=8 if s==4 else 9*2**(s-4)
        assert at_most(s,s-2)[0]==target
        digits=[4,2] if s==4 else [3,3]+[2]*(s-4)
        assert prod(digits)==target and sum(b-1 for b in digits)==s
        mixed(target-1,digits)
    print('s=4..14, depth s-2: all width bounds and all counts match the constructions')
    for s,expect in [(11,384),(12,576),(13,1024),(14,1536)]:
        M,widths=at_most(s,4)
        assert M==expect,(s,M,widths)
        F,ws=at_most(s,4,sharper)
        print('depth four,',s,'gates: triple product',M,'with groups of four',F,'at',ws)
    assert at_most(13,4,sharper)[0]==960
    for k in range(1,1001):
        n=(22*k+1)//3
        assert n>=7*k and n+(n+1)//2>=11*k and 2*n<=15*k
        for h in range((n+1)//2,n+1):
            a=min(h,4*k)
            assert a+2*(4*k-a)<=n-3*k
    print('four-gate budget checked through k=1000')

small()
layers()

# Apply the integer requirement backwards. The four-gate group can occupy
# any position among the triples within the same level.
def need(w,k):
    if w<4 or w%3!=1:
        return k*factor(w)
    q=(w-4)//3
    return min(((22*(4**i*k)+1)//3)*4**(q-i) for i in range(q+1))

finest=max((need(x,need(y,need(z,2))),(x,y,z))
           for x,y,z in product(range(13),repeat=3) if x+y+z<=12)
assert finest==(940,(1,1,10))
print('13 gates with integer rounding',finest)
