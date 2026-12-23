"""Check the Note 191 normal forms and count on finite instances. Python 3.9+."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import gcd, isqrt, lcm, prod

# Matrices are row-major four-tuples. Steps are multiplied on the left.
I = (1,0,0,1)
Z = (0,0,0,0)


def mul(X, Y):
    a,b,c,d = X
    e,f,g,h = Y
    return (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h)


def apply(X, v):
    a,b,c,d = X
    x,y = v
    return (a*x+b*y,c*x+d*y)


def scale(t, X):
    return tuple(t*x for x in X)


def det(X):
    a,b,c,d = X
    return a*d-b*c


def inv(X):
    a,b,c,d = X
    return scale(F(1,det(X)),(d,-b,-c,a))


def conjugate(X, B):
    return mul(mul(inv(B), X), B)


def clear(X):
    d = lcm(*(x.denominator for x in X))
    return tuple(x.numerator*(d//x.denominator) for x in X), d


def projective_key(X):
    Y,_ = clear(X)
    first = next(x for x in Y if x)
    return tuple(x//gcd(*Y) * (1 if first > 0 else -1) for x in Y)


def U(s):
    return (1-16*s,16*s,-16*s,1+16*s)


def parameters(states):
    # Include even the isolated triples in the Lean vertex type.
    vertices = states + 1 + 6*states*(states+1) + 3
    m = vertices-1
    p = []
    candidate = 16*m+2
    while len(p) < 4:
        if all(candidate % j for j in range(2, isqrt(candidate)+1)):
            p.append(candidate)
        candidate += 1
    return tuple(p)


@lru_cache(None)
def matrix(p, e):
    s,t,i,j,x,y,mark = e
    kappa = lambda b: 2**(3-b)*prod(p)**(4+b)
    mu = prod(F(q)**(8*(x+(b+1)*y)) for b,q in enumerate(p))
    g = (mu*kappa(j)/kappa(i),mark*kappa(j),0,1)
    A = mul(U(t),mul(g,U(-s)))
    assert det(A) > 0
    return A


# State 0 has vertex 0. Vertex 1 is Left, 2 is halt, 3 Down, 4 Right.
# All other active vertices are assigned consecutive unused labels.
LOOP = ((-1,2),(-1,3),(-2,5),(-3,5),(-2,10),(-3,15))
EXITS = tuple((s,) for s in LOOP[:4]) + (((-1,5),),((-1,5),(-2,10)))


def alphabet(machine):
    m = len(machine)
    X = [0] + [4+i for i in range(1,m)] + [2]
    rules = []
    for s,(op,*dest) in enumerate(machine):
        rules.append((X[s],op,X[dest[0]]))
        if op >= 2:
            rules.append((X[s],op+2,X[dest[1]]))
    E = [(x,x,0,0,7,-1,0) for x in X[:-1]]
    for i,(s,op,t) in enumerate(rules):
        u = 4 + m + i
        E.extend([(s,u,0,0,7,-1,16),(u,u,0,0,*LOOP[op],0)])
        E.extend((u,t,0,0,*step,16) for step in EXITS[op])
    E.extend([(2,3,0,1,0,1,0),(3,4,1,2,0,0,0),(4,1,2,3,0,0,0),
              (1,1,3,3,-1,0,0)])
    for mark in (0,-16):
        E.extend([(3,3,1,1,0,-1,mark),(4,4,2,2,1,0,mark)])
    assert max(max(e[:2]) for e in E) < m+1+6*m*(m+1)+3
    target = 4*len(rules)+8-sum(op==2 for op,*_ in machine)
    p = parameters(m)
    keys = {projective_key(matrix(p,e)) for e in E}
    assert len(keys) == len(E) == target
    return E


def counts():
    for states in (1,2):
        options = [(i,t) for i in (0,1) for t in range(states+1)]
        options.extend((i,t,z) for i in (2,3) for t in range(states+1)
                       for z in range(states+1))
        sizes = [len(alphabet(M)) for M in product(options,repeat=states)]
        print("states, machines, exact alphabet sizes:",states,len(sizes),sorted(set(sizes)))


def walk(N):
    # One-rule increment-and-halt program. N = 2^n.
    E = [(0,0,0,0,7,-1,0)]*(N-1) + [(0,5,0,0,7,-1,16)]
    E += [(5,5,0,0,-1,2,0)]*(7*N-1) + [(5,2,0,0,-1,2,16),(2,3,0,1,0,1,0)]
    E += [(3,3,1,1,0,-1,-16 if h in (14*N,N) else 0) for h in range(14*N,-1,-1)]
    E += [(3,4,1,2,0,0,0)]
    E += [(4,4,2,2,1,0,-16 if x==7*N else 0) for x in range(1,7*N+1)]
    E += [(4,1,2,3,0,0,0)]
    assert len(E)==29*N+4
    return E


def word(generators, edges, no_pole=False):
    W = I
    d = 1
    for e in edges:
        G, w = generators[e]
        W = mul(G,W)
        d *= w
        if no_pole:
            assert W[3] != 0
    return W,d


def one_entry():
    p = parameters(1)
    P = prod(p)
    K,J = 8*P**4,P**7
    H = prod(q**(8*(7-j)) for j,q in enumerate(p,1))
    a,c = 289*K-16,272*K-15
    A,D = 272*K-16,256*K-15
    B = (15,17*K,16,1)
    C = (15,16*K,16,1)
    E = alphabet(((0,1),))
    standard = {e:clear(matrix(p,e)) for e in E}
    mortality = {e:clear(conjugate(matrix(p,e),B)) for e in E}
    membership = {e:clear(scale(8*D if e[2:4]==(0,1) else 1,
                                    conjugate(matrix(p,e),C))) for e in E}
    assert all(det(X)>0 for X,d in mortality.values())
    assert any(d>1 for X,d in membership.values())
    print("one-rule primes, inner alphabet:", p, len(E))
    for n in range(4):
        N = 2**n
        y = H**N
        m = J*c*y-a
        edges = walk(N)
        first = matrix(p,(0,0,0,0,0,N,17))
        P_end = mul(U(-1),matrix(p,(1,1,3,3,-7*N,N,-1)))
        Q = first
        v = (Q[1],Q[3])
        assert v==(17*K,1)
        R = tuple(i*j for i in v for j in P_end[:2])
        R0 = (0,0,1,m)
        assert m>0 and R0 == scale(-y,conjugate(R,B))
        assert mul(R0,R0)==scale(m,R0)!=Z
        W,d = word(standard,edges)
        assert W==scale(d,mul(U(1),(F(J*y,K),-16*J*y,0,1)))
        assert mul(R,mul(W,R))==Z
        Wb,db = word(mortality,edges,True)
        assert mul(R0,mul(Wb,R0))==Z
        assert apply(Wb,(0,c))==(-m*db,db)
        target = (P**3*D**2*y+128*A,8*A,128,8)
        assert min(target)>0 and gcd(*target)==1 and det(target)==8*P**3*D**2*y
        Wc,dc = word(membership,edges)
        assert Wc==scale(dc,target)
        assert apply(target,(-K,c))==(8*D*(A-J*D*y),8*D)
        # A missing transition or an extra switch fails, even projectively.
        for bad in (edges[1:],edges+[(4,1,2,3,0,0,0)]):
            V,_ = word(mortality,bad)
            assert mul(R0,mul(V,R0))!=Z
        # Removing one mandatory erasure preserves endpoints but spoils balance.
        bad = [e[:-1]+(0,) if e[2]==2 and e[-1]==-16 else e for e in edges]
        V,_ = word(mortality,bad)
        assert mul(R0,mul(V,R0))!=Z
        print("n, letters, bits in m, bits in varying target entry:",
              n,len(edges),m.bit_length(),target[0].bit_length())
        # Insert extra Right and Left steps around their switch. For the
        # valid one-rule run the tail q after the switch is empty.
        if n==0:
            right = (4,4,2,2,1,0,0)
            left = (1,1,3,3,-1,0,0)
            switch = (4,1,2,3,0,0,0)
            assert edges[-1] == switch
            for i,j in product(range(7),repeat=2):
                extension = [right]*i+[switch]+[left]*j
                D0,d0 = word(membership,extension)
                S0,s0 = membership[switch]
                assert (scale(s0,D0)==scale(d0,S0)) == (i==j)
                V,_ = word(mortality,edges[:-1]+extension, i==j)
                assert (mul(R0,mul(V,R0))==Z) == (i==j)
            print("49 terminal right/left count pairs tested, exactly 7 successes")
        if n==0:
            trials = 0
            for length in range(4):
                for short in product(E,repeat=length):
                    V,_ = word(mortality,short)
                    assert mul(R0,mul(V,R0))!=Z
                    trials += 1
            print("unsuccessful words of length 0 through 3:",trials)


if __name__=='__main__':
    pole = (1,-1,1,0)
    assert apply(pole,(0,1))==(-1,0)
    assert apply(pole,(-1,0))==(-1,-1)
    half = (F(1,2),0,0,1)
    assert apply(half,(1,0))==(F(1,2),0)
    assert apply(clear(half)[0],(1,0))==(1,0)
    counts()
    one_entry()

if __name__=='__main__':
    # Quartz et al., Eq. (B.1). The first counter here is their counter zero.
    i0,i1,j0,j1=88,73,80,28
    r=i0+i1+2*(j0+j1)
    nonsingular=(i0+i1+j0+j1)+3*r+j1+8
    assert r==377 and nonsingular==4*r+8-j0==1436
    print('Given the cited instruction counts:',r,'rules,',nonsingular,'fixed nonsingular letters,',nonsingular+1,'with the singular input')
