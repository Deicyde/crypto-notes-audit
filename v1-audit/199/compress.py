"""Exact positive sections, open interval compressions and projected grid errors."""
from fractions import Fraction as F
from itertools import product
from math import isqrt, prod

if not __debug__:
    raise RuntimeError("Enable assertions")

def domain(weights):
    return list(product(*(range(len(w)) for w in weights)))

def profiles(table,weights,pointwise=False):
    """Return the reach probabilities, one for each coalition and bit."""
    n=len(weights)
    out=[]
    for q in range(1<<n):
        rows={}
        keep=[j for j in range(n) if not (q>>j)&1]
        den=prod(sum(weights[j]) for j in keep)
        for x,bit in table.items():
            if not pointwise and any(weights[j][x[j]]==0 for j in range(n)):
                continue
            y=tuple(x[j] for j in keep)
            rows[(y,bit)]=prod(weights[j][x[j]] for j in keep)
        out.extend(F(sum(m for (_,b),m in rows.items() if b==c),den) for c in (0,1))
    return out

def compress(weights,table,i):
    # Use integer lengths. Every open interval and every interior boundary
    # has its own representative. Boundary points have weight zero.
    d=sum(weights[i])
    cut={}
    for x,bit in table.items():
        y=x[:i]+x[i+1:]
        cut[y]=cut.get(y,0)+weights[i][x[i]]*(1-bit)
    ends=sorted({0,d,*cut.values()})
    samples=[]
    for lo,hi in zip(ends,ends[1:]):
        if lo:
            samples.append((2*lo,0))
        samples.append((lo+hi,hi-lo))
    weights=weights[:i]+(tuple(b for a,b in samples),)+weights[i+1:]
    table={x:int(samples[x[i]][0]>2*cut[x[:i]+x[i+1:]]) for x in domain(weights)}
    def locate(t):
        assert 0<t<1
        return sum(int(t*d>=h)+int(t*d>h) for h in ends[1:-1])
    return weights,table,locate

def run(w):
    n=len(w)
    original=domain(w)
    decreases=point_changes=grid_over=tests=0
    for mask in range(1<<len(original)):
        t={x:(mask>>j)&1 for j,x in enumerate(original)}
        weights=w
        p=profiles(t,w)
        point_changes += profiles(t,w,True)!=p
        locators=[]
        for i in range(n):
            weights,t,loc=compress(weights,t,i)
            locators.append(loc)
            r=profiles(t,weights)
            assert p[:2]==r[:2] and all(y<=x for x,y in zip(p,r))
            decreases += p!=r
            p=r
        assert profiles(t,weights,True)==p
        for m in range(1,5):
            g=((1,)*m,)*n
            indices=[[f(F(2*a+1,2*m)) for a in range(m)] for f in locators]
            grid={x:t[tuple(indices[j][a] for j,a in enumerate(x))] for x in domain(g)}
            for j,(a,b) in enumerate(zip(p,profiles(grid,g))):
                outside=n-bin(j//2).count("1")
                assert b<=a+1-F(2*m-1,2*m)**outside
                grid_over+=b>a
                tests+=1
    print('weights',w,'tables',1<<len(original),'pointwise changes',point_changes,
          'strict compression steps',decreases,'midpoint tests',tests,'overshoots',grid_over)

run(((1,2),(3,2),(1,3)))
run(((0,1),(1,1),(2,1)))

# For the balanced square, the two reach probabilities along a dummy set
# are both 1/2. Along a set varying one active coordinate the bound on the
# one-probability is 1/sqrt(2). Compare using integers, for any grid side.
for m in range(1,5001):
    # largest projected support with mass at most 1/sqrt(2)
    a=isqrt((m*m)//2)
    assert 2*a*a<m*m<2*(a+1)**2
print('strict two-support area bound for every side 1..5000')
