"""Small exact finite checks of the counts in Sharp.md. No third-party libraries."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O.")


def bitrank(vectors):
    pivots={}
    for row in vectors:
        while row:
            col=row.bit_length()-1
            if col not in pivots:
                pivots[col]=row
                break
            row ^= pivots[col]
    return len(pivots)


def subspaces(n):
    zero=frozenset([0])
    seen={zero}
    queue=[zero]
    for W in queue:
        for x in range(1,1<<n):
            if x in W:
                continue
            L=W | frozenset(y^x for y in W)
            if L not in seen:
                queue.append(L)
                seen.add(L)
    return seen


def shadow():
    # All subspaces of a 2 by 2 bivariate box of polynomials over F_2.
    spaces=subspaces(4)
    assert len(spaces)==67
    for delta in (1,2,3):
        side=2+delta
        def shift(x,i,j):
            return sum(1<<((a+i)*side+b+j) for a,b in product(range(2),repeat=2)
                       if x>>(a*2+b)&1)
        tight=0
        for W in spaces:
            v=bitrank(W)
            h=bitrank(shift(x,i,j) for x in W
                      for i,j in product(range(delta+1),repeat=2))
            assert 4*h >= side**2*v
            tight += int(4*h==side**2*v)
        print(f"delta={delta}: all 67 binary bivariate subspaces passed, {tight} equalities.")


def pmul(a,b):
    v=0
    while a:
        if a&1: v ^= b
        b <<= 1
        a >>= 1
    return v


def array():
    # One-variable miniature. Evaluate an array column on the later
    # vector (1,t). Each polynomial is encoded by its coefficient bits.
    byjets=defaultdict(Counter)
    allout=Counter()
    for a,b in product(range(8),repeat=2):
        value=a^(b<<1)
        byjets[a&3,b&3][value]+=1
        allout[value]+=1
    assert len(allout)==16 and set(allout.values())=={4}
    for (ja,jb), counts in byjets.items():
        visible=(ja^(jb<<1))&3
        assert counts==Counter(visible^(h<<2) for h in range(4))
    print("Array slot: all 64 columns, 16 recorded-jet fibers, uniform on all four hidden outputs.")


def posterior():
    # A second miniature: one variable, Q=2, B=3, delta=2, m=1, n'=3.
    # The jet omits t^2. For each L we sample v uniformly in its actual
    # kernel, retaining the varying cardinality in the conditional weights.
    q,b,delta,m,n,s=2,3,2,1,3,2
    T=b+delta
    matrices=list(product(range(1<<(delta+1)),repeat=n))
    candidates=list(product(range(1<<b),repeat=n))
    sizes=Counter()
    weight=defaultdict(F)
    full={v for v in candidates if bitrank(v)==b}
    assert len(full)==168
    accepted=Counter()
    allpairs=0
    for L in matrices:
        key=tuple(a&3 for a in L)
        rows=[v for v in candidates if pmul(L[0],v[0])^pmul(L[1],v[1])^pmul(L[2],v[2])==0]
        sizes[len(rows)]+=1
        assert len(rows) >= 2**(n*b-m*T)
        for v in rows:
            allpairs+=1
            if v in full:
                ans=tuple(x&3 for x in v)
                accepted[key,v]+=1
                weight[key,ans]+=F(1,2**n*len(rows))
    # Each of the 64 possible recorded matrices has eight lifts.
    # A spanning candidate solves at most one lift, as T-s=3.
    assert set(accepted.values())=={1}
    cap=F(1,2**(s*(n-m)))
    assert max(weight.values()) <= cap
    assert F(allpairs,len(matrices)) <= len(subspaces(b))*2**(n*b-m*T)
    print(f"Posterior: {len(matrices)} polynomial matrices x {len(candidates)} candidates.")
    print("Kernel size -> matrix count:",sorted(sizes.items()))
    print("Largest joint mass of a prescribed jet and spanning:",max(weight.values()),"cap",cap)


def boxes():
    for cutoffs in ((3,2),(4,2,3),(5,3,2)):
        final=1+sum(b-1 for b in cutoffs)
        for d in (2,3):
            whole=set(product(range(final),repeat=d))
            hidden={u for u in whole if max(u)>=2}
            V={u for u in product(range(cutoffs[0]),repeat=d) if max(u)>=2}
            for bound in cutoffs[1:]:
                W=list(product(range(bound),repeat=d))
                V={tuple(x+y for x,y in zip(a,b)) for a in V for b in W}
            assert V==hidden
            print(f"Box {cutoffs} in {d} variables: all {len(V)} nonsquare-free monomials generated.")


def intervening():
    # One variable over F_2. Start with u_1=u_2=(1,0) and final
    # polynomial f_4=1. The third slot is an array A of degree <3
    # in every entry, constrained by A_00=0. Then draw f_2=y
    # uniformly subject to A(u_1,y)=0. Condition on A(u_1,-),
    # the whole intervening output y and the jet of A at zero.
    fibers=defaultdict(Counter)
    sizes=Counter()
    for a,b,c in product(range(8),repeat=3):
        arr=((0,a),(b,c))
        choices=[(x,y) for x,y in product(range(8),repeat=2)
                 if pmul(arr[0][0],x)^pmul(arr[0][1],y)==0]
        sizes[len(choices)]+=1
        for y in choices:
            jet=tuple(x&3 for row in arr for x in row)
            key=(arr[0],y,jet)
            fibers[key][b>>2,c>>2]+=F(1,512*len(choices))
    assert sum(sum(c.values()) for c in fibers.values())==1
    assert len(sizes)>1
    for c in fibers.values():
        assert len(c)==4 and len(set(c.values()))==1
    print(f"Intervening stage: {len(fibers)} fibers, all four hidden pairs equiprobable in each.")
    print("Intervening kernel size -> array count:",sorted(sizes.items()))


def totals():
    print("Section 6 exact inequalities. The displayed endpoints are rounded out in units of 1e-9.")
    for d in range(3,17):
        s=2**d
        R=32*d*d*s
        B=[2*R**j for j in reversed(range(d))]
        delta=[sum(x-1 for x in B[i+1:]) for i in range(d)]
        C=[(1+F(b,a))**d for a,b in zip(B,delta)]
        assert all(delta[i]>=B[i+1] for i in range(d-2))
        A=s*sum(c-1 for c in C[:-2])
        assert C[-2]==(1+F(1,2*R))**d
        assert F(d-2,32*d) <= A <= A*C[-2] <= F(s,32*s-1)
        if d in (3,4,5,6,8,12,16):
            print(f"d={d:2}: [{10**9*A//1}, {-(-10**9*A*C[-2]//1)}]")


if __name__=="__main__":
    shadow()
    array()
    posterior()
    boxes()
    intervening()
    totals()
