"""Note 148. Exact F2 matrices and integer coefficients, no dependencies."""
from collections import defaultdict
from functools import cache
from itertools import product
from fractions import Fraction

# Bit indices u,v,x,y are 0,1,2,3. Subset masks index rows and columns.
def f(z):
    u, v, x, y = [(z >> j) & 1 for j in range(4)]
    return x & (1 ^ u ^ v ^ (u & v) ^ (y & (u ^ v)))

def subsets(mask):
    return tuple(t for t in range(16) if t & mask == t)

def xor_all(values):
    z = 0
    for v in values:
        z ^= v
    return z

# In Lean we first multiply on the entire cube, including x and y.
# Evaluate each product at the vertices, then invert the subset sums.
@cache
def full(b):
    return tuple(sum((sum(f(z ^ b) for z in subsets(s) if z & t == t) % 2) << s
                     for s in range(16)) for t in range(16))

# In the paper first restrict x,y and all other fixed variables.
# Multiply in the algebra of squarefree monomials in the remaining bits.
@cache
def reduced(b,free):
    active = subsets(free)
    terms = [s for s in active if sum(f(b ^ z) for z in subsets(s)) % 2]
    return tuple(xor_all(1 << (t | s) for s in terms) for t in active)

def mask(S):
    return sum(1 << s for s in S)

def block(M, rows):
    return tuple(M[t] & mask(rows) for t in rows)

@cache
def multiply(A, B, rows):
    return tuple(xor_all(a for a,t in zip(A,rows) if v >> t & 1) for v in B)

@cache
def cut(M, rows, selected, h, k):
    if k == 4:
        return M
    index = {t: (h+(selected & t).bit_count()) >> k for t in rows}
    return tuple(v & mask(s for s in rows if index[t] == index[s]) for t,v in zip(rows,M))

def span(vectors):
    out = {0}
    for v in vectors:
        out |= {x ^ v for x in out}
    return out

def dimension(S):
    assert len(S) and not (len(S) & (len(S)-1))
    return len(S).bit_length()-1

@cache
def data(M,rows,g):
    # beta(r,s) from the two ranks of the indicated corners.
    deg = {t: sum(a for i,a in enumerate(g) if t >> i & 1) for t in rows}
    image = span(M)
    low = []
    above = []
    H = []
    for r in range(5):
        cols = [v for v,t in zip(M,rows) if deg[t] <= r]
        def rank(s):
            take = mask(t for t in rows if deg[t] >= s)
            return dimension(span(v & take for v in cols))
        low.append(rank(r)-rank(r+1))
        above.append(sum(rank(r+m)-rank(r+m+1) for m in range(1,13)))
        forbidden = mask(t for t in rows if deg[t] > r)
        H.append(dimension({v for v in image if not (v & forbidden)}))
        assert low[r] == H[r] - (H[r-1] if r else 0)
    return low,above,H

@cache
def contribution(fine,coarse,rows,g):
    # Direct use of the two different matrices in the correction term.
    delta = tuple(x ^ y for x,y in zip(fine,coarse))
    assert multiply(delta,delta,rows) == (0,)*len(rows)
    both = multiply(coarse,fine,rows)
    for M in (fine,coarse,both):
        assert multiply(M,M,rows) == M
    a,c,Hf = data(fine,rows,g)
    b,_,Hc = data(coarse,rows,g)
    _,d,_ = data(both,rows,g)
    J = [u-v for u,v in zip(c,d)]
    assert J[-1] == 0
    for r in range(5):
        assert J[r] == Hc[r]-Hf[r]
        assert b[r]-a[r] == J[r]-(J[r-1] if r else 0)
    return J

# Terms are (coefficient, exponent of q, exponent of A, exponent of B).
# A and B are Lean's free weights, twice the paper's alpha_1 and alpha_2.
# Use four times the individual factors, including the fair choice of g.
fixed = [(4,0,0,0),(-2,0,1,0),(-2,1,1,0),(-2,0,0,1),(-2,2,0,1)]
def factor(g,state):
    if g==0:
        return fixed
    i,j = int(g==1),int(g==2)
    if state == -1: return [(2,0,i,j)]
    return [(1,-state*g,0,0),(-2,0,i,j)]

def collect(stage,weights,sign,J):
    for a,i,j,k in weights[0]:
        for b,s,t,u in weights[1]:
            for r,v in enumerate(J):
                if v:
                    stage[i+s+r,j+t,k+u] += a*b*sign*v

def run(paper):
    out = [defaultdict(int) for _ in range(4)]
    count = 0
    for c in (1,2):
        for g in product((0,1,2) if paper else (1,2), repeat=2):
            selected = mask(i for i in range(2) if g[i] == c)
            for state in ( [(-1,-1)] if paper else product((-1,0,1),repeat=2) ):
                weights = [factor(w,s) for w,s in zip(g,state)]
                free = mask(i for i in range(2) if g[i] and state[i]==-1)
                forced = mask(i for i in range(2) if state[i]==1)
                rows = tuple(t|forced for t in subsets(free))
                for b in range(16):
                    pair = -1 if (b>>2) in (1,2) else 1
                    sign = (1 if c==1 else -1)*pair
                    for h in (range(8) if paper else [0]):
                        if paper:
                            M = reduced(b,free)
                            chain = [cut(M,rows,selected,h,k) for k in range(5)]
                        else:
                            M = full(b)
                            all_rows = subsets(15)
                            stages = [cut(M,all_rows,selected,0,k) for k in range(5)]
                            chain = [block(stage,rows) for stage in stages]
                            # Lean forms the product before taking the submatrix.
                            for k in range(4):
                                total = multiply(stages[k+1],stages[k],all_rows)
                                assert block(total,rows) == multiply(chain[k+1],chain[k],rows)
                            # Also check the restricted picture with the inherited shift.
                            offset = (forced & selected).bit_count()
                            loc = reduced(b ^ forced,free)
                            for k in range(5):
                                small = cut(loc,subsets(free),selected,offset,k)
                                assert chain[k] == tuple(v << forced for v in small)
                        for k in range(4):
                            J = contribution(chain[k],chain[k+1],rows,g)
                            collect(out[k],weights,sign,J)
                            count += 1
    den = 4**2*16*(8 if paper else 1)
    print('paper' if paper else 'Lean', count, 'transitions')
    return [{p:Fraction(v,den) for p,v in line.items() if v} for line in out]

if __name__ == '__main__':
    L,P = run(False),run(True)
    def scaled(D, a):
        return {k: a*v for k,v in D.items()}

    def add(*Ds):
        z = defaultdict(int)
        for D in Ds:
            for k,v in D.items():
                z[k] += v
        return {k:v for k,v in z.items() if v}

    def at(D,q,A,B):
        return sum(v*q**i*A**j*B**k for (i,j,k),v in D.items())

    # Compare Laurent coefficients before specializing any parameter.
    X = scaled({(0,2,0):-1,(0,0,2):1,(1,0,2):1},Fraction(1,64))
    T = scaled({(1,2,0):1,(0,2,0):-1,(0,0,2):1,(1,0,2):1,
                (2,0,2):-1,(3,0,2):-1},Fraction(1,32))
    assert L == [X, add(T,scaled(X,-1)), {}, {}]
    assert P == [scaled(T,Fraction(i,16)) for i in (4,6,3,3)]
    assert add(*L) == add(*P) == T
    print("All coefficients match the two decompositions and the common total.")
    assert sum(f(z)*(-1)**(z.bit_count()-(z&3).bit_count()) for z in range(16)) == 2
    assert all(any(f(z) != f(z ^ (1<<i)) for z in range(16)) for i in range(4))
    print("Pair coefficient of the rank function = 1/8. All four inputs matter.")
    for q in (Fraction(1),Fraction(1001,1000)):
        a = Fraction(1,4)
        V,W = [[at(d,q,a,a) for d in ds] for ds in (L,P)]
        assert V[0] == q/1024 and sum(W) == -q*(q-1)*(q+2)/512
        print("q =",q,"A = B = 1/4")
        print("Lean ", *V)
        print("paper", *W)
        if q>1:
            print("ratio of sums of absolute values", sum(map(abs,V))/sum(map(abs,W)))
