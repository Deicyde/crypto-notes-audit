"""Independent lower bounds and integer ranges for Note 216, Section 7.
Run with python3 -B verify_tables.py PATH_TO_PINNED_CHECKOUT [EXECUTABLE].
Use a dash in place of the checkout to omit comparisons with the original code.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import isqrt, floor
from pathlib import Path
from subprocess import check_output
import sys

if not __debug__:
    raise SystemExit("Run without -O")
compare = sys.argv[1] != "-"
if compare:
    root = Path(sys.argv[1]).resolve()
    pin = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'
    where = Path('notes/000216-cubic-bisection-tree-bound/code')
    for name in ('check.py','patterns.py','rule.py','sums.c','tables.h'):
        f = where / name
        assert (root/f).read_bytes() == check_output(['git','-C',root,'show',pin+':'+str(f)])
    sys.path.insert(0,str(root/where))
    import check as source
    import rule
    assert Path(source.__file__).resolve() == root/where/'check.py'
    assert Path(rule.__file__).resolve() == root/where/'rule.py'
    assert source.ROUNDS==240 and source.STABLE_ROUND==230
    assert source.MAX_X==192 and source.BAND==21
    assert tuple(rule.MESSAGES)==tuple(range(-5,6)) and rule.LABELS==(-2,-1,1,2)

def atan(d):
    # Degrees 223 and 225, ending with negative and positive terms.
    x=sum(F((-1)**j,(2*j+1)*d**(2*j+1)) for j in range(112))
    return x,x+F(1,225*d**225)

pi_lo,pi_hi=(4*(a+b) for a,b in zip(atan(2),atan(3)))
S=1<<192
def root_bounds(a):
    t=isqrt(a.numerator*S*S//a.denominator)
    return F(t,S),F(t+1,S)

glo=root_bounds(1/(2*pi_hi))[0]
ghi=root_bounds(1/(2*pi_lo))[1]
blo,bhi=root_bounds(F(4087,8192))

def exp_lower(t):
    # Round t/64 up. Use an odd Taylor polynomial at the rounded argument.
    q=-(-t.numerator*S//(64*t.denominator))
    assert 0<=q<=S
    lo=hi=y=S
    for j in range(1,46):
        lo=lo*q//(S*j)
        hi=-(-hi*q//(S*j))
        y+=lo if j%2==0 else -hi
    assert y>=0
    for _ in range(6):
        y=y*y//S
    return F(y,S)

@lru_cache(None)
def cdf(x):
    if x<0:
        a,b=cdf(-x)
        return 1-b,1-a
    if x>8:
        return cdf(F(8))[0],F(1)
    # Integrate the Taylor polynomials for exp(-t^2/2) directly.
    term=x
    total=F(0)
    for j in range(202):
        total+=term/(2*j+1)
        if j==200:
            upper=total
        term*=(-x*x)/(2*(j+1))
    assert 0<=total<=upper
    return F(1,2)+glo*total,F(1,2)+ghi*upper

B=1<<63
k=F(499999999,500000000)
xs=range(-192,193)
zs=range(-384,385)
ds=[floor(2**35*glo*exp_lower(F(x*x,2048))/32) for x in xs]
assert min(ds)>=0 and max(ds)<2**31
if compare:
    assert ds==source.density_table()
noise=[]
w={}
for z in zs:
    start=round(blo*z)-10
    row=[]
    for x in range(start,start+21):
        radius=max(abs(x-z*beta) for beta in (blo,bhi))
        assert radius<=F(21,2)
        row.append(floor(B*k*k*F(2,3)*glo*exp_lower(radius*radius*F(2,9))))
    assert min(row)>=0 and max(row)<B and sum(row)<=B
    assert -282<=start<=282
    noise.extend([start]+row)
    w[z]=(start,row)
if compare:
    assert noise==source.noise_table()
print("verified",len(ds),"density and",21*len(w),"noise entries")

label_inputs={}
for eta in (1,-1):
    labels=[]
    for s in range(-576,577):
        cut=[(0,0)]+[cdf(8*(bound-F(s,32))) for bound in
                     (-F(115,64),-eta*F(319,10000),F(115,64))]+[(1,1)]
        r=[floor(B*max(0,cut[i+1][0]-cut[i][1])) for i in range(4)]
        assert min(r)>=0 and max(r)<B and sum(r)<=B
        labels.extend(r)
    if compare:
        assert labels==source.label_table(eta)
    label_inputs[eta]=labels
    print("eta",eta,"verified",len(labels),"label entries")

def send(l,a,b):
    if abs(l)==2:
        return 5 if l>0 else -5
    def score(c):
        return min(5,max(c*l,0)+max(c*a,0)+max(c*b,0))
    return score(1)-score(-1)

def plus(e,l,a,b,c):
    if abs(l)==2:
        return l>0
    median=sorted((a+send(l,b,c),b+send(l,c,a),c+send(l,a,b)))[1]
    return median>0 if e==1 else median>=0

M=range(-5,6)
for e in (1,-1):
    types=set()
    for l,a,b in product((-2,-1,1,2),M,M):
        assert send(l,a,b)==send(l,b,a)
        if compare:
            assert send(l,a,b)==rule.psi(l,a,b)
        good=[]
        for c in M:
            answer=plus(e,l,a,b,c)
            assert answer==plus(e,l,b,a,c)
            if compare:
                assert answer==rule.is_plus(e,l,a,b,c)
            assert answer!=plus(-e,-l,-a,-b,-c)
            if answer:
                good.append(c)
        types.add((send(l,a,b),tuple(good)))
    assert len(types)<=16
    print("eta",e,"checked",4*11**3,"color decisions,",len(types),"final types")

# C[z] bounds every convolution with these totals, irrespective of the allocation.
conv=[0]*769
for i,a in enumerate(ds):
    for j,b in enumerate(ds):
        conv[i+j]+=a*b
assert 2*max(ds)<2**32 and max(conv)<2**64
envelope=[0]*385
for z,c in zip(zs,conv):
    start,row=w[z]
    for x,v in enumerate(row,start):
        if -192<=x<=192:
            envelope[x+192]+=c*v
envelope=[x//B for x in envelope]
joint=sum(envelope)**2>>64
assert max(envelope)<2**64 and (max(envelope)>>35)<2**31
assert joint<2**128 and joint>>14<2**64
print("largest doubled density",2*max(ds))
print("largest convolution",max(conv))
print("largest row bound",max(envelope),"of",2**64)
print("largest bound after shift by 35",max(envelope)>>35)
print("bound on sum of all joint accumulators",joint)
print("bound on sum after final shift",joint>>14)

# Bound exp(-x) above by the reciprocal of a positive partial sum.
r=F(2,1)/F(3,64)**2-1+64
x=2*pi_lo**2*1024/r
term=total=F(1)
for j in range(1,81):
    term*=x/j
    total+=term
assert k*(1+2/(total-1))<=1
print("Poisson discount verified")
if compare:
    print("all generated inputs and local decisions agree with the pin")

if len(sys.argv)>2:
    observed={}
    for e in (1,-1):
        def shape(l,a,b):
            return send(l,a,b)+5,sum(1<<(c+5) for c in M if plus(e,l,a,b,c))
        shapes=[shape(l,a,b) for l,a,b in product((-2,-1,1,2),M,M)]
        classes=sorted(set(shapes))
        assert len(classes)==14 and shapes[0]!=shapes[-1]
        stream=(ds+noise+label_inputs[e]+[n for pair in classes for n in pair]
                +[classes.index(t) for t in shapes])
        a,b=map(int,check_output([sys.argv[2]],input=' '.join(map(str,stream)),text=True).split())
        vals=[int(F(n*10**7,2**62)*k**2) for n in (a,b)]
        print("eta",e,"scaled by 2^62 before kappa^2",a,b,"ten-millionths",*vals,flush=True)
        observed[e]=[F(v,10**7) for v in vals]
        targets=(5000012,4599423) if e==1 else (4999982,4599393)
        assert all(x>=y for x,y in zip(vals,targets))

    # Apply the established truncation bound to each event separately.
    err=F(1,2**160)
    cut=1-observed[1][1]-observed[-1][1]+2*err
    bias=F(1,2)-min(observed[1][0],observed[-1][0])+err
    assert cut<F(8012,100000) and bias<F(1,100000)
    overhead=F(1,2**115)+F(1,2**524999)
    assert 3*cut/2+bias+overhead<F(1202,10000)
    print("cut, bias and bisection inequalities passed")
