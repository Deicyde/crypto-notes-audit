"""Scalar-symmetric bucket models and exact checks of the integer arguments.
These small fields model the symmetry. They are not Tanner parameters."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import comb, factorial, gcd, lcm, prod

if not __debug__:
    raise RuntimeError("Enable assertions")

def odd_den(x):
    c = x.denominator
    return c // (c & -c)

def odd(p,m):
    return (1-(1-2*p)**m)/2

def coeff(a,c,r):
    """Coefficient of z^r in (1-z)^a (1+z)^c."""
    return sum((-1)**j*comb(a,j)*comb(c,r-j) for j in range(r+1))

def scaled(b,N,r):
    x,y = 1,(b-2)*N
    for i in range(1,r+1):
        x,y = y,(b-2)*N*y+b*b*i*(i+3-N)*x
    return x

def model(e,K,poly,hmax):
    N = 1<<e
    Q = N-1
    b = 1<<K
    s = N//b
    kappa = K-1
    m = 5
    times = b
    u = F(1,b)
    theta = F(1,1<<kappa)/odd(u,m)
    assert 0 < theta <= 1 and odd_den(1/theta)==1
    def step(x):
        return (x<<1) ^ (poly if x >= N//2 else 0)
    v = 1
    orbit = set()
    for j in range(Q):
        orbit.add(v)
        v = step(v)
    assert v==1 and orbit==set(range(1,N))
    # Bit (a*b+y) marks whether the word belongs to bucket y of the
    # projection of X^a times the word to its last K bits.
    masks = []
    for z in range(N):
        bits = bytearray(Q*b//8)
        v = z
        for j in range(Q):
            i = b*j+(v&(b-1))
            bits[i//8] |= 1<<(i%8)
            v = step(v)
        masks.append(int.from_bytes(bits,'little'))
    assert all(v.bit_count()==Q for v in masks)
    hits = [0]*(Q*b)
    for z in range(N):
        v = z
        for j in range(Q):
            hits[b*j+(v&(b-1))] += 1
            v = step(v)
    assert min(hits)==max(hits)==s
    assert all((masks[0]&v).bit_count()==s-1 for v in masks[1:])
    assert gcd(Q,s-1)==1
    p2 = F((masks[0]^masks[1]).bit_count(), Q*b)
    assert p2==2*u*(1-F(s-1,Q))
    print('field',N,'buckets',b,'pair',p2,'seeds',Q*b)
    for h in range(2,hmax+1):
        r = h-2
        # Affine changes take any two positions to 0 and 1 and merely
        # permute the seeds. Count each subset containing this pair.
        hist = Counter()
        for rest in combinations(range(2,N),r):
            mask = masks[0]^masks[1]
            for z in rest:
                mask ^= masks[z]
            hist[mask.bit_count()] += 1
        count = comb(N-2,r)
        assert sum(hist.values())==count
        probs = [F(k,Q*b) for k in hist]
        H = coeff(s-2,N-s-2,r)
        baseline = F(count-(1-u)*coeff(s,N-s-2,r)-u*coeff(s-2,N-s,r),2)
        assert F(sum(k*c for k,c in hist.items()),Q*b) == baseline + H*p2
        assert scaled(b,N,r)==factorial(r)*b**r*H
        a = scaled(b,1,r)
        assert (scaled(b,N,r)-a)%Q==0 and 0<a<=b**(2*r)
        need = Q//gcd(Q,a)
        d1 = lcm(*(odd_den(p) for p in probs))
        d2 = lcm(*(odd_den(1-(1-p)**times) for p in probs))
        d3 = lcm(*(odd_den(theta*odd(p,m)) for p in probs))
        assert d1%need==0 and d2==d1**times and d3%(d1**m)==0
        print(' weight',h,'sets through pair',count,'H',H,'required factor',need,
              'actual odd lcm',d1,'repeat xors checked',times,m)

model(5,3,0b100101,6)
model(7,5,0b10000011,5)
model(11,6,0b100000000101,3)

# Test the small-residue calculation separately, without making enormous
# fields or lists. Here n is a multiple of e, e is prime and e>2Kr.
residues = 0
for e in (127,257,521):
    Q = 2**e - 1
    for K in range(2,21):
        b = 2**K
        for r in range(min(K,(e-1)//(2*K))+1):
            a = scaled(b,1,r)
            assert 0 < a <= b**(2*r) < Q
            for n in (e,2*e,7*e):
                assert (scaled(b,2**n,r)-a)%Q==0
                residues += 1
print('small-residue checks',residues)

# Verify exact marginal, mixture mass and pointwise probability losses.
mixes = 0
for k in range(4,15):
    alpha = F(1,2**k)
    for K in range(k+1,k+6):
        u = F(1,2**K)
        m = 2**(K-k+1)+1
        f = odd(u,m)
        scale = 1<<((4*m-1).bit_length())
        lam = F((alpha*scale)//f,scale)
        mu = (alpha-lam*f)/u
        assert odd_den(lam)==odd_den(mu)==1
        assert 0<=lam<=F(16,27) and 0<=mu<=F(1,4) and lam+mu<=1
        assert lam*f+mu*u==alpha
        for d in sorted({1,2**(k-4),2**(k-3)-1}):
            eps = 8*d*alpha
            assert 0<eps<1
            for Delta in {1,d}:
                p = (1-eps/2)*Delta*u
                assert (1-alpha**2)*(lam*odd(p,m)+mu*p) >= (1-eps)*Delta*alpha
                mixes += 1
print('bounded-bit soundness checks',mixes)
loss = F(297,1000)
assert F(255,256)*(loss-loss**2/2)>F(1,4)
for size in range(1,2001):
    for r in (8,10,12):
        M = 1<<((size-1).bit_length()+r)
        assert (M//size)*size*2**r >= (2**r-1)*M
print('modulo sampler lower bounds',6000,'ordinary test margin',F(255,256)*(loss-loss**2/2)-F(1,4))
