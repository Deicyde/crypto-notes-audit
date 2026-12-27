"""Independent orbit count for the five-vertex step. No third-party packages."""
from functools import lru_cache
from itertools import product
from math import comb
import sys

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

def mul(a,b):
    cols = list(zip(*b))
    return [[sum(x*y for x,y in zip(row,col)) for col in cols] for row in a]

def power(a,n):
    v = [[int(i==j) for j in range(len(a))] for i in range(len(a))]
    for _ in range(n):
        v = mul(v,a)
    return v

def tr(a):
    return sum(a[i][i] for i in range(len(a)))

def step(c):
    # Solve (A-cI)S=A by expressing rows 1,...,4 in terms of row 0.
    d = c**3*(c-1)**2 + 1
    a = [[1,1,0,0,0],[0,1,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[d,0,0,0,0]]
    r = [[x-c*(i==j) for j,x in enumerate(row)] for i,row in enumerate(a)]
    # S_(i+1) = A_i + (c-A_ii) S_i. The coefficient of S_0
    # in the last equation is d - c^3(c-1)^2 = 1.
    def advance(i,row):
        return [x+(c-a[i][i])*y for x,y in zip(a[i],row)]
    z = [0]*5
    for i in range(4):
        z = advance(i,z)
    s = [advance(4,z)]
    for i in range(4):
        s.append(advance(i,s[-1]))
    assert mul(r,s)==mul(s,r)==a and min(map(min,s))>0
    return a,r,s

def reduce(a,b):
    return [[x%b for x in row] for row in a]

def rotations(w):
    return [w[i:]+w[:i] for i in range(len(w))]

def count(r,s,k,need_sign):
    # Explicitly number every parallel edge. Each edge records its endpoints,
    # intermediate vertex and two labels. The chart is the same in both orders.
    n = len(r)
    edges = [[[] for _ in r] for _ in r]
    for i,j,l in product(range(n),repeat=3):
        for x,y in product(range(r[i][l]), range(s[l][j])):
            edges[i][j].append((i,j,l,x,y))
    turns = number = 0
    pairs = []
    def visit(start,i,w):
        nonlocal turns,number
        if len(w)==k:
            assert i==start
            if any(w[t:]+w[:t] <= w for t in range(1,k)):
                return
            image = tuple((e[2],f[2],e[1],e[4],f[3]) for e,f in zip(w,w[1:]+w[:1]))
            rots = rotations(image)
            least = min(rots)
            assert rots.count(least)==1
            # If shifting the image by t gives the base point, its turn is -t.
            turns -= rots.index(least)
            number += 1
            if need_sign:
                pairs.append((w,least))
            return
        # A strictly least rotation must start with a least edge.
        for j in ([start] if len(w)==k-1 else range(start,n)):
            for e in edges[i][j]:
                if not w or e>=w[0]:
                    visit(start,j,w+(e,))
    for i in range(n):
        visit(i,i,())
    pairs.sort()
    targets = [p[1] for p in pairs]
    assert len(set(targets))==len(pairs)
    inversions = sum(x>y for i,x in enumerate(targets) for y in targets[i+1:])
    return number, turns%k, inversions

def direct(r,s,m,verbose=False):
    a=mul(r,s)
    counts = {}
    k = m
    while k:
        counts[k] = count(r,s,k,k<m)
        if k%2: break
        k //= 2
    fixed = tr(power(a,m))
    if m==3:
        assert 3*counts[m][0]+tr(a)==fixed
    else:
        assert sum(k*row[0] for k,row in counts.items())==fixed
    u = (counts[m][1]+(m//2)*sum(row[2] for row in counts.values()))%m
    if verbose:
        print(f"m={m}, closed words={fixed}, (orbit count, turn sum modulo length, inversions at shorter lengths)={counts}, residue={u}")
    return u

@lru_cache(None)
def scalar_table():
    return [[direct([[i]],[[j]],4) for j in range(5)] for i in range(5)]

def weights(t):
    # Newton interpolation in the binomial basis through order four.
    v=[1]
    for i in range(1,5):
        v.append(v[-1]*(t-i+1)//i)
    return [sum((-1)**(i-j)*comb(i,j)*v[i] for i in range(j,5)) for j in range(5)]

def scalar(x,y):
    return sum(a*b*z for a,row in zip(weights(x),scalar_table())
               for b,z in zip(weights(y),row))%4

A,R,S=step(6)
assert min(map(min,power(A,8)))>0
assert min(map(min,mul(power(A,215),R)))>0
assert [tr(power(A,i)) for i in range(1,5)]==[2]*4
print("A^8 and A^215 R strictly positive, RS=SR=A, S strictly positive")
print("S =",S)
for c in (150,294):
    _,r,s = step(c)
    assert reduce(r,144)==reduce(R,144) and reduce(s,144)==reduce(S,144)
res = []
for m,b in ((2,4),(3,9),(4,8)):
    x,y = reduce(R,b),reduce(S,b)
    g = direct(x,y,m,True)
    if m==4:
        # Changing one multiplicity by 8 only affects degree four in
        # that multiplicity. All four occurrences then use the same
        # ordered pair, hence use just one entry in the opposite matrix.
        correction = sum(scalar(R[i][j],S[j][i])-scalar(x[i][j],y[j][i])
                         for i,j in product(range(5),repeat=2))%4
        print("degree-four correction modulo 4 =",correction)
        g = (g+correction)%4
    res.append(g)
assert res==[1,1,1]
print("signed step residues =",res)
def cl(t):
    return t[1]%3,(t[2]-2*t[0])%4
def times(j):
    return tuple((j*x)%m for m,x in zip((2,3,4),res))
assert len({cl(times(j)) for j in range(12)})==12
exchange = (1,0,2)
for t in product(range(2),range(3),range(4)):
    assert (cl(t)==(0,0))==(t in ((0,0,0),exchange))
assert times(6)==(0,0,2) and cl(times(6))!=(0,0)
print("12 distinct classes, sixth power",times(6),"has nonzero class",cl(times(6)))
if len(sys.argv)>1:
    # Optional cross-check against the pinned upstream implementation.
    sys.path.insert(0,sys.argv[1])
    from obstruction import sgc,vanishes
    assert [sgc(R,S,m) for m in (2,3,4)]==res
    assert not vanishes(R,S,[0,2,0,0,0,5401])
    print("Upstream sign-gyration numbers and nonvanishing agree")
