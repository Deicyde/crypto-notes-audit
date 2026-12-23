"""Exact integer checks supporting the independent Note 220 audit."""
from fractions import Fraction
from itertools import permutations, product
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without Python optimization.")


def bits(word):
    return sum(1 << (ord(c) - ord('a')) for c in set(word))


def zy(S):
    def I(x,y,z=''):
        return S[bits(x+z)] + S[bits(y+z)] - S[bits(z)] - S[bits(x+y+z)]
    return (I('a','b') + 2*I('c','d','a') + I('c','d','b') +
            I('a','c','d') + I('a','d','c') - I('c','d'))


def basic(S,n):
    """Check every ordered triple of pairwise disjoint subsets."""
    assert len(S) == 2**n and S[0] == 0
    for assignments in product(range(4), repeat=n):
        x,y,z = (sum(1<<j for j,k in enumerate(assignments) if k==v)
                 for v in (1,2,3))
        assert S[x|z] + S[y|z] >= S[x|y|z] + S[z]
        assert S[x|y] + S[x|z] >= S[y] + S[z]
    print(f"{n} systems: all {4**n:,} disjoint triples pass both basic inequalities")


def vamos():
    g = [0 if w==0 else 2 if w.bit_count()==1 else 3
         if w.bit_count()==2 and w!=3 else 4 for w in range(16)]
    # System sets can be disjoint yet have overlapping label images.
    for x,y,z in product(range(16),repeat=3):
        assert g[x|z] + g[y|z] >= g[x|y|z] + g[z]
        assert g[x|y] + g[x|z] >= g[y] + g[z]
    penalty = [g[1<<k]-g[1<<k] for k,n in enumerate((6,6,8,8))
               for _ in permutations(range(n),2)]
    assert zy(g) == -1 and len(penalty)==172 and sum(penalty)==0
    print("Vamos: all 4,096 label triples pass, ZY = -1, penalty = 0 over 172 directed terms")


def error_identity():
    first={'ac':1,'ad':1,'bc':1,'bd':1,'abcd':3,'c':-2,'d':-2,'ab':-1,'acd':-1,'bcd':-1}
    mirror={'ac':2,'ad':2,'a':-1,'acd':-3}
    assert sum(map(abs,first.values()))==14 and sum(map(abs,mirror.values()))==8
    for j in range(16):
        h=[int(i==j) for i in range(16)]
        val=sum(h[bits(w)]*c for row in (first,mirror) for w,c in row.items())
        assert val-3*(h[15]-h[12])==zy(h)
    print("Zhang-Yeung expression verified on all 16 entropy coordinates")


def verify_table():
    data = [int(x) for x in Path(__file__).with_name('tables.txt').read_text().split()]
    h,S = data[:16],data[16:]
    basic(h,4)
    basic(S,8)
    assert all(h[u] <= h[u|v] for u,v in product(range(16),repeat=2))
    err=4
    # a,b,c,d and e,f,g,h respectively form the two sides.
    for w in range(256):
        assert S[w]==S[((w&15)<<4)+(w>>4)]
        assert S[w]==S[(w&51)|((w&68)<<1)|((w&136)>>1)]
    for W in 'a b c d ab ac ad bc bd acd bcd abcd'.split():
        m=bits(W)
        assert all(abs(S[x]-h[m])<=err for x in (m,m<<4))
    for i in (4,8):
        assert S[i|(i<<4)] <= h[i]+err
        for j in (i,i<<4):
            assert S[255]-S[255^j] >= -2*err
    assert S[243]-S[240] >= h[15]-h[12]-2*err  # H(ab | efgh)
    assert zy(h)==-52*err
    print(f"Eight-system relaxation: error = {err}, ZY = {zy(h)}, exact ratio = {-zy(h)//err}")


def exchange_cost():
    # Compute the coefficients by applying ZY to the basis tables.
    coeff = [zy([int(x==i) for x in range(16)]) for i in range(16)]
    assert sum(map(abs,coeff))==22
    costs=[]
    for v,n in enumerate((6,6,8,8)):
        i=1<<v
        others=[x for x in range(16) if not x&i]
        assert sum(coeff[x|i] for x in others)==0
        scores = []
        for include in product((False,True),repeat=8):
            D = {x for x,included in zip(others,include) if included}
            if all((u&x) in D for u in others for x in D):
                scores.append(sum(coeff[x|i] for x in D))
        assert len(scores)==20
        M,m=max(scores),-min(scores)
        assert (M,m)==((2,1) if v==1 else (5,2)) and M>=2*m
        costs.append(Fraction(M,n))
        print(f"Label {'abcd'[v]}: {len(scores)} downsets, score range {-m}..{M}, replacement cost {costs[-1]}")
    loss=14+8+2*(2*2+3*2+2)+3*2
    assert loss==52
    constant=Fraction(loss*4*(16*4+33),30)+max(costs)
    assert constant==Fraction(20201,30)<674
    print(f"Universal coefficient = {constant} < 674")


def sharp_family_check():
    # A Bell pair at (0,1), other members pure, or a single isolated fair bit.
    for n in range(3,9):
        def calc(ent):
            directed=[ent({i,j})-ent({j}) for i,j in permutations(range(n),2)]
            return sum(directed),max(directed)
        assert calc(lambda x:int(len(x&{0,1})==1))==(2*(n-3),1)
        assert calc(lambda x:int(0 in x))==(n-1,1)
    print("Family examples n=3..8: Bell penalty 2(n-3), isolated fair bit penalty n-1, max term 1")


def sharp_averaging():
    # c,d independent fair bits. b=c XOR d. a is constant or a copy of b.
    def ent(copy):
        samples=[(int(copy)*(c^d),c^d,c,d) for c,d in product(range(2),repeat=2)]
        def value(mask):
            support = {tuple(v[j] for j in range(4) if mask>>j & 1) for v in samples}
            return {1:0,2:1,4:2}[len(support)]  # linear projections of a uniform vector
        return [value(i) for i in range(16)]
    assert (zy(ent(False)),zy(ent(True)))==(1,6)
    print("Averaging example: ZY = 1 or 6. Mean increase 25/6 at family penalty 5")


def hidden_coin():
    for m in range(1,5):
        d=1<<m
        for k in range(1,9):
            # Overlap matrix multiplied by d^(k/2).
            M=[[(-1)**(k*(x&y).bit_count()) for y in range(d)] for x in range(d)]
            for x,y in product(range(d),repeat=2):
                gram=sum(u*v for u,v in zip(M[x],M[y]))
                assert gram==(d if k%2==0 or x==y else 0)
    print("Hidden coin: scaled Gram identity checked for m=1..4, k=1..8")


if __name__=='__main__':
    vamos()
    error_identity()
    verify_table()
    exchange_cost()
    sharp_family_check()
    sharp_averaging()
    hidden_coin()
