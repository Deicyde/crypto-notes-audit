"""Measure open lifts and lamp errors separately, then check their union."""
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product

if not __debug__:
    raise RuntimeError("Enable assertions")

def binary_rank(rows):
    pivots = {}
    for x in rows:
        while x:
            b = x.bit_length()
            if b not in pivots:
                pivots[b] = x
                break
            x ^= pivots[b]
    return len(pivots)

def test(p,b):
    n = len(p)
    opened = {i for i in range(n) if p[i]!=i}
    lamps = {i for i in range(n) if b[i]}
    bad = len(opened|lamps)
    # Count cycles with no sign change and cycles with even sign parity.
    unseen = set(range(n))
    clean = even = 0
    while unseen:
        j = next(iter(unseen))
        cycle = set()
        while j in unseen:
            cycle.add(j)
            unseen.remove(j)
            j = p[j]
        assert j in cycle
        clean += len(cycle)>1 and not (cycle & lamps)
        even += len(cycle & lamps)%2==0
    rows = [(1<<j)^(1<<p[j]) for j in range(n)]+[1<<j for j in lamps]
    assert binary_rank(rows)==bad-clean
    points = tuple(2*p[j]+(b[j]^a) for j in range(n) for a in range(2))
    assert sum(i!=v for i,v in enumerate(points))==2*bad
    assert n-even<=bad-clean<=bad<=len(opened)+len(lamps)
    return points,(n-even,bad-clean,bad,len(opened & lamps))

two = {}
total = 0
for n in range(1,7):
    for p in permutations(range(n)):
        for b in product(range(2),repeat=n):
            action,stats = test(p,b)
            if n==2:
                # Compute rank(I-R) independently from the entries for two sheets.
                matrix = [[int(i==j)-int(p[i]==j)*(-1)**b[i] for j in range(2)]
                          for i in range(2)]
                (a,c),(d,e) = matrix
                rank = 2 if a*e!=c*d else int(any((a,c,d,e)))
                assert rank==stats[0]
                two[action] = stats
            total += 1
print("cycle constraint ranks and point counts:",total,"signed permutations on 1..6 sheets")

identity = (0,1,2,3)
tau = (1,0,3,2)
def mul(p,q):
    return tuple(q[x] for x in p)
times = {(p,q):mul(p,q) for p in two for q in two}
assert len(two)==8 and all(v in two for v in times.values())
assert all(times[tau,p]==times[p,tau] for p in two)

# Vertex types A_b, B_c, C_a. AB(00,01,10) and BC(00,01) form a tree.
# After fixing its labels, AB11, BC10, BC11 and all four CA labels are free.
hist = Counter()
overlap = savings = 0
for ab11,bc10,bc11 in product(two,repeat=3):
    partial = [(0,0,0,0)]
    for a,b in product(range(2),repeat=2):
        choices = []
        for ca in two:
            pair = []
            for c in range(2):
                ab = ab11 if b and c else identity
                bc = (bc10,bc11)[a] if c else identity
                around = times[times[ab,bc],ca]
                error = times[around,tau] if a and b and c else around
                pair.append(two[error])
            choices.append(tuple(x+y for x,y in zip(*pair)))
        partial = [(x+i,y+j,z+k,w+l) for x,y,z,w in partial for i,j,k,l in choices]
    for rank,cost,bad,both in partial:
        assert 2<=rank<=cost<=bad<=16
        hist[bad] += 1
        overlap += both>0
        savings += cost<bad
assert sum(hist.values())==8**7 and min(hist)==2
print("tree-normalized octahedral assignments",sum(hist.values()))
print("overlap",overlap,"strict clean-cycle saving",savings)
print("minimum union",min(hist),"of 16, attained by",hist[min(hist)],"assignments")
print("union histogram",sorted(hist.items()))
r = Q(119,1024)
for name,a,b,h in [('relations',Q(1,200),Q(1,200),Q(1,200)),
                   ('sofic table',Q(2,600),Q(2,600),Q(3,600))]:
    print(name,"fixed fraction at least",1-a-(h+3*b)/r)
