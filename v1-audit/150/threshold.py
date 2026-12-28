"""Exact finite correlation tests and numerical checks of the asymptotic threshold."""
from decimal import Decimal as D, getcontext
from itertools import product
from fractions import Fraction as F
getcontext().prec=55

def rank(rows):
    basis={}
    for v in rows:
        while v:
            j=v.bit_length()-1
            if j not in basis:
                basis[j]=v
                break
            v ^= basis[j]
    return len(basis)

def test_small(b):
    # Enumerate all masks on x and y, all coefficient differences, and all
    # fixed values off the mask. A signed Walsh sum over the free bits is exact.
    width=2*b
    full=(1<<width)-1
    checked=0
    zeros=0
    for g in range(1<<(width-1)):
        matrix=[(g>>i)&((1<<b)-1) for i in range(b)]
        signs=[]
        for u in range(1<<width):
            y=u>>b
            phase=sum((r&y).bit_count() for i,r in enumerate(matrix) if u>>i&1)
            signs.append((-1)**phase)
        for mask in range(full+1):
            rows=[r&(mask>>b) for i,r in enumerate(matrix) if mask>>i&1]
            peak=1<<(mask.bit_count()-rank(rows))
            totals={}
            for i,sgn in enumerate(signs):
                outside=i&(full^mask)
                totals[outside]=totals.get(outside,0)+sgn
            assert abs(totals[0])==peak
            assert all(abs(t) in (0,peak) for t in totals.values())
            checked+=len(totals)
            zeros+=sum(t==0 for t in totals.values())
    print("b",b,"restricted sums",checked,"zero sums",zeros)

def penalty(x):
    return D(1)-x+x*x.ln()

def bracket():
    lo,hi=D('0.3733646177016740'),D('0.3733646177016742')
    assert penalty(lo)>lo*D(2).ln() and penalty(hi)<hi*D(2).ln()
    print("decimal bracket",lo,hi)
    for x in map(D,['0.01','0.025']):
        print("epsilon",x,"total shortage rate",f"{1-D(2).ln():.10f}",
              "one-side rate",f"{penalty(x):.10f}","required",f"{x*D(2).ln():.10f}")
    # Rational bounds on logarithms via the positive atanh series.
    def log_bounds(x):
        z=(x-1)/(x+1)
        assert 0<=z<1
        n=46
        low=2*sum(z**(2*i+1)/(2*i+1) for i in range(n))
        return low,low+2*z**(2*n+1)/((2*n+1)*(1-z*z))
    for a,wanted in ((F(lo),1),(F(hi),-1)):
        lower,upper=log_bounds(2/a)
        assert (1-a-a*upper>0 if wanted>0 else 1-a-a*lower<0)
    print("both endpoint signs certified by rational bounds")
    assert F(11,128)<F(1,9) and F(11,32)<F(2,5)
    assert F(1,800)<F(1,768)==F(1,32)/24<=F(1,256)
    assert 2*1600**2<2300**2
    print("criterion and cover constants checked")

def sparse_obstruction():
    # Necessary condition. Fix the columns that are all zero, then check the
    # remaining number of distinct coefficient constraints by exhaustive counts.
    tests=0
    for b in range(1,6):
        for m in range(1,1<<b):
            I=[i for i in range(b) if m>>i&1]
            for n in range(1,1<<b):
                J=[j for j in range(b) if n>>j&1]
                if len(I)<len(J):
                    continue
                sums={i+j for i in I for j in J}
                for t in range(1,len(J)+1):
                    fixed={i+j for i in I for j in J[:t]}
                    free=sorted(sums-fixed)
                    assert len(fixed)<=len(I)*t
                    for assignment in product(range(2),repeat=len(free)):
                        g=dict.fromkeys(fixed,0)
                        g.update(zip(free,assignment))
                        assert rank([sum(g[i+j]<<k for k,j in enumerate(J)) for i in I])<=len(J)-t
                        tests+=1
    print("zero-column assignments checked",tests)

if __name__=='__main__':
    assert __debug__
    for b in range(1,5):
        test_small(b)
    sparse_obstruction()
    bracket()
