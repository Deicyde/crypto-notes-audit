"""Small exact checks of both sides of the padded RAM construction."""
from itertools import combinations, product
from collections import Counter
from fractions import Fraction
from math import comb

assert __debug__
def subsets(xs):
    return [set(c) for k in range(len(xs)+1) for c in combinations(xs,k)]

def extract(n, k):
    points = list(product(range(n), repeat=k))
    masks = subsets(range(n))
    bits = range((n-1).bit_length())
    tests = singles = 0
    for W in subsets(points):
        possible = False
        for box in product(masks,repeat=k):
            inside = {w for w in W if all(val in s for val,s in zip(w,box))}
            if all(box):
                maps = [sorted(s)+[min(s)]*(n-len(s)) for s in box]
                assert set(product(*maps)) & W == inside
            else:
                assert not inside
            guess = tuple(sum(1<<b for b in bits if any((w[i]>>b)&1 for w in inside))
                          for i in range(k))
            if len(inside)==1:
                possible = True
                assert guess in inside
                singles += 1
            if guess in W:
                assert W
            tests += 1
        assert possible == bool(W)
    print('grid',n,k,'relation/box pairs',tests,'unique recoveries',singles)
extract(2,3)
extract(3,2)
for w in range(1,513):
    D = 1 << (2*w-1).bit_length()
    assert 2*w <= D < 4*w
    p = Fraction(w,D)*(1-Fraction(1,D))**(w-1)
    assert p >= Fraction(w,D)-Fraction(w*(w-1),D*D) >= Fraction(1,8)
print('exact isolation bounds checked for projection sizes 1 through 512')

# For every ordered triple of positions, two bits suffice to separate it.
total=0
for n in range(3,34):
    for triple in combinations(range(n),3):
        assert any(len({(x>>i & 1,x>>j & 1) for x in triple})==3
                   for i,j in product(range(n.bit_length()),repeat=2))
        total+=1
print('separated index triples',total)

# Compare distributions before and after projection, separately for each
# hidden triple, including the terms where its missing summand is uniform.
def laws(q,Q,xor):
    n,m=3,4
    def add(row):
        if xor:
            return row[0]^row[1]^row[2]
        return sum(row)%Q
    def project(x): return x%q
    rows=list(product(range(Q),repeat=m))
    exact=Counter()
    base=Counter()
    for row in product(range(q),repeat=n):
        exact[row,project(add(row))] += 1
        for t in range(q):
            base[row,t] += 1
    def equal(a,b):
        assert a.keys()==b.keys()
        assert all(a[key]*b.total()==b[key]*a.total() for key in b)
    for J in combinations(range(m),3):
        planted=Counter()
        target=Counter()
        for row in rows:
            x=tuple(map(project,row[:n]))
            y=add([row[j] for j in J])
            target[x,project(y)]+=1
            if y==0:
                planted[x]+=1
        good=J==(0,1,2)
        equal(target,exact if good else base)
        equal(planted,Counter({x:v for (x,t),v in (exact if good else base).items() if t==0}))
    print('full planted and target laws', 'xor' if xor else 'sum',Q,'to',q,'rows',len(rows))
laws(3,6,False)
laws(2,4,True)

# Exact dyadic blocks, including the gaps at jumps in K, with delta 1/4.
def K(n): return 4 << ((n.bit_length()-1)//4)
indices=unused=0
n=1
for m in range(4,131073):
    while (n+1)*K(n+1)<=m: n+=1
    assert n*K(n)<=m<2*(n+1)*K(n)
    if m-n*K(n)<K(n):
        indices+=1
    else: unused+=1
print('slot positions',indices,'gap positions',unused)

# The third part alone is masked. Both incident edge tables must change.
rows=0
for m in (2,3,4,5):
    for mask in subsets(range(m)):
        if not mask: continue
        f=sorted(mask)+[min(mask)]*(m-len(mask))
        for i,j in product(range(m),repeat=2):
            def wt(a,b): return (i-j)+(2*i-a)+(2*b-3*j)
            assert any(wt(z,z)==0 for z in mask)==any(wt(f[z],f[z])==0 for z in range(m))
            rows+=1
print('triangle row restrictions',rows)
