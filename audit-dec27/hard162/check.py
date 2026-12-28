"""Finite tests of the combinatorial arguments, independent of the Lean checks."""
from collections import Counter
from fractions import Fraction
from itertools import product

def split(x):
    initial,_,rest=x.partition("0")
    return len(initial),rest

def unary(n):
    return "1"*n+"0"

def parse(x):
    d,y=split(x)
    w,z=split(y)
    a,_=split(z)
    return d,w,a

def restore(x):
    d,y=split(x)
    w,z=split(y)
    return unary(d)+"1"+unary(w)+"1"+z

def words(n):
    return map("".join,product("01",repeat=n))

tested=0
for n in range(15):
    eligible=set()
    for x in words(n):
        d,w,a=parse(x)
        if w*a:
            eligible.add(x)
        tested+=1
    images=set(map(restore,words(n-2))) if n>=2 else set()
    assert eligible<=images and len(eligible)*4<=2**n
print(f"Checked the two required marks and the restoration map on {tested} strings through length 14.")

tables=predictors=ties=0
for q,b in [(0,3),(1,3),(2,3),(3,2)]:
    labels=range(1<<q)
    for row in product(labels,repeat=1<<b):
        seen=Counter()
        counts=[0]*(1<<q)
        for cell in row:
            counts[cell]+=seen[cell]%2
            seen[cell]+=1
        # The best and worst cell-constant predictors choose separately per cell.
        lo=sum(counts)
        hi=len(row)-lo
        assert hi-lo==sum(c%2 for c in seen.values())<=2**q
        if hi-lo==2**q:
            ties+=1
        for j in range(q):
            hits=sum(counts[k] if (k>>j)&1 else seen[k]-counts[k] for k in labels)
            assert lo<=hits<=hi
            predictors+=1
        tables+=1
print(f"Exhausted {tables} signature tables and {predictors} coordinate scores. The cell bound is sharp on {ties} tables.")

# Machine words 0 and 2 do not halt. The first halting word controls all later deadlines.
def answer(seq,t):
    return next((s>>1 for s in seq[:t] if s&1),None)
pairs=0
for seq in product(range(4),repeat=6):
    for t in range(7):
        for u in range(t,7):
            b=answer(seq,t)
            if b is not None:
                assert int(answer(seq,u)==1)==b
            pairs+=1
print(f"Checked {pairs} pairs of deadlines on all six-step two-bit traces, including nonhalting traces.")

# A complete sample prefix code. This is a check of syntax only.
code=["0","10","110","111"]
assert all(not x.startswith(y) for x in code for y in code if x!=y)
total=Fraction(0)
for n in range(18):
    syntax={c+"1"*w+"0"*(n-len(c)-w) for c in code for w in range(2,n-len(c))}
    total+=Fraction(len(syntax),2**n)
    assert 2*total<=1
print(f"Sample prefix code, sum of eligible densities through length 17 = {total} < 1/2.")
