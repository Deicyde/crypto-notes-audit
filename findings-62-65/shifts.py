"""Note 195. Matrix identities mod z^3, then the true and swapped axis calculations."""
from functools import reduce
from operator import xor
if not __debug__:
    raise RuntimeError('Run without Python optimization.')

# Sets of exponent pairs encode F_2[x,y] polynomials. Four polynomials
# (a,b,c,d) encode [[1+c z^2, a z], [b z, 1+d z^2]] modulo z^3.
O = frozenset()
I = O,O,O,O
one = frozenset({(0,0)})
def times(P,Q):
    return reduce(xor, (frozenset((i+k,j+l) for k,l in Q) for i,j in P), O)
def matrix(A,B):
    a,b,c,d = A
    e,f,g,h = B
    return (a^e, b^f, c^g^times(a,f), d^h^times(b,e))
def row(poly):
    return poly,O,O,O
def col(poly):
    return O,poly,O,O
def X(i):
    return frozenset({(i,0)})
def Y(i):
    return frozenset({(0,i)})
def truncate(A,axis,P):
    return tuple(frozenset(m for m in B if m[axis]<P) for B in A)
def shift(A,axis):
    # Translate one variable by 1. In characteristic two, the odd
    # binomial coefficients in degree n are indexed by submasks of n.
    def move(poly):
        values = set()
        for i,j in poly:
            n = v = (i,j)[axis]
            while True:
                values ^= {(v,j) if axis==0 else (i,v)}
                if not v: break
                v = (v-1)&n
        return frozenset(values)
    return tuple(map(move,A))
def point(A):
    return tuple(len(B)%2 for B in A)  # x=y=1

U,V = row(one),col(one)
assert matrix(U,V)!=matrix(V,U)
W = I
for k in (1,2,3):
    P = 64**k
    W = matrix(matrix(row(X(8*(P//64)) ^ X(8*P)),col(Y(P//64) ^ Y(P))), W)
    R = matrix(row(X(8*P)),W)
    C = matrix(col(Y(P)),W)
    for axis,step,M in ((0,U,R),(1,V,C)):
        assert shift(W,axis)==W
        assert shift(M,axis)==matrix(step,M)
        assert truncate(M,axis,P)==truncate(W,axis,P)
    base = truncate(truncate(W,0,P),1,P)
    T = tuple(a^b^c for a,b,c in zip(truncate(R,1,P),truncate(C,0,P),base))
    assert truncate(truncate(T,0,P),1,P)==base
    fails=[]
    for axis,step in ((0,U),(1,V)):
        a,b = shift(T,axis),matrix(step,T)
        assert truncate(a,1-axis,P)==truncate(b,1-axis,P)
        fails.append(truncate(a,axis,P)!=truncate(b,axis,P))
    assert fails==[True,False]
    assert T==truncate(C,0,P) and truncate(R,0,P)==R
    assert shift(T,1)==matrix(V,T)
    assert all(i<=8+16*j and j<=1+16*i for poly in T for i,j in poly)
    assert point(W)==(0,0,0,0)
    assert point(R)==point(U) and point(C)==point(V)
    assert point(truncate(R,1,P))==point(matrix(U,V))
    assert point(truncate(C,0,P))==point(matrix(V,U))
    print(f'P={P}: finite product invariant, separate exact shifts, merged transverse shifts OK')
print('At (1,1), (a,b,c,d) for finite, x first, y first:',
      point(W),point(matrix(U,V)),point(matrix(V,U)))

# Field F_64 in the polynomial basis with t^6 + t + 1 = 0.
def mul(a,b):
    out = 0
    while b:
        if b&1: out ^= a
        b >>= 1
        a <<= 1
        if a&64: a ^= 67
    return out
def power(a,n):
    b = 1
    while n:
        if n&1: b=mul(a,b)
        a=mul(a,a)
        n >>= 1
    return b
assert all(power(t,63)==1 for t in range(1,64))

# phi evaluated on the axes is the 63rd power of the relevant
# off-diagonal coordinate. The diagonal z^2 term vanishes there.
for e in (8,1):
    P = 64**2
    assert 63*8 < P
    # The exponent 63 has six one bits, so every binomial term is odd.
    exponents = [e*(63-i+P*i) for i in range(64)]
    assert [n for n in exponents if n<P] == [e*63]
    assert [n//P for n in exponents if n%P==0] == [e*63]
    correct,swapped = [],[]
    for t in range(64):
        # Original product multiplied by the step prior to truncation.
        correct.append(power(power(t,e)^power(t,e),63))
        # Translation first, using the invariance of the finite product.
        value = reduce(xor,(power(t,n) for n in exponents if n<P),0)
        extracted = reduce(xor,(power(t,n//P) for n in exponents if n%P==0),0)
        assert value == extracted == bool(t)
        swapped.append(value)
    assert correct==[0]*64
    print(f'e={e}: correct nonzero count={sum(correct)}, swapped nonzero count={sum(swapped)}, swapped reduced degree=63')
