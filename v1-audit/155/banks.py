"""Check a single acyclic graph on all 65,536 inputs, plus the general slot estimates."""
from fractions import Fraction
from itertools import product
from math import comb

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

# b = 2. Words zero and one are the prescribed blocks. A guarded wire
# is shorthand for disjoint private paths testing the entire other row.
N = 1 << 16
all_inputs = (1 << N) - 1
def bitmask(k):
    run = 1 << k
    return all_inputs // ((1 << run)+1) << run

literal = {(k,1):bitmask(k) for k in range(8)}
literal.update({(k,0):all_inputs ^ literal[k,1] for k in range(8)})
def rowmask(j):
    return ((1<<256)-1) << (256*j)
row = [(j & 15,j >> 4) for j in range(256)]
external = sum(rowmask(j) for j,(a,b) in enumerate(row) if a == b)

# A shortened instance of the proof. Each of two stages uses two
# one-level trees, with unused levels and zero coefficients suppressed.
schedule = []
deferred = 0
for a,b in row:
    u = (a+b) % 4
    v = (u+1) % 4
    def key(x,i,j):
        return ((x>>i)&1,(x>>j)&1)
    valid = a != b
    collide = valid and key(a,u,v) == key(b,u,v)
    k = ((a^b) & -(a^b)).bit_length()-1 if valid else 0
    z = (k+1)%4
    def table(i,j,active):
        return {key(x,i,j):x for x in [a,b]} if active else {}
    schedule.append([(u,v,table(u,v,valid and not collide)),(k,z,table(k,z,collide))])
    deferred += collide
assert 0 < deferred < 240

edges = []
vertices = 0
def node():
    global vertices
    vertices += 1
    return vertices-1
def wire(x,y,pred=None):
    if pred is None:
        mask = all_inputs
    else:
        mask = sum(rowmask(j) for j,s in enumerate(schedule) if pred(s))
    if mask:
        edges.append((x,y,mask,None))
def test(x,y,i,t):
    edges.append((x,y,literal[i,t],i))

# Each guarded connection is active once or not at all. The local
# forward and reversed query trees have leaves indexed by 0 and 1.
def lookup(src,yes,no,start,stage,i):
    for value in [0,1]:
        gate = node()
        test(src,gate,start+i,value)
        for ok,dst in [(True,yes),(False,no)]:
            L,R = [node(),node()], [node(),node()]
            for k in range(4):
                a,b = node(),node()
                wire(gate,a,lambda s:s[stage][0]==k)
                wire(b,dst,lambda s:s[stage][1]==k)
                for q in [0,1]:
                    test(a,L[q],start+k,q)
                    test(R[q],b,start+k,q)
            for l,r in product(range(2),repeat=2):
                def active(s):
                    cell = s[stage][2].get((l,r))
                    return (cell is not None and ((cell>>i)&1)==value)==ok
                wire(L[l],R[r],active)

s,t,dead,curr,first = [node() for _ in range(5)]
edges += [(s,t,external,None),(s,curr,all_inputs^external,None)]
# Equality of the selected words, with rejection on first mismatch.
for i in range(4):
    nxt = node() if i < 3 else t
    for v in [0,1]:
        tmp = node()
        test(curr,tmp,i,v)
        test(tmp,nxt,4+i,v)
        test(tmp,first,4+i,1-v)
    curr = nxt
curr = first
for start in [0,4]:
    for stage in [0,1]:
        miss = node() if (start,stage) != (4,1) else dead
        for i in range(4):
            nxt = node() if i < 3 else t
            lookup(curr,nxt,miss,start,stage,i)
            curr = nxt
        curr = miss

# Compute the truncated counts 0, 1, >=2 simultaneously on all inputs.
out = [[] for _ in range(vertices)]
indeg = [0]*vertices
for a,b,mask,label in edges:
    out[a].append((b,mask))
    indeg[b] += 1
queue = [i for i,n in enumerate(indeg) if not n]
seen,multi = [0]*vertices,[0]*vertices
seen[s] = all_inputs
for a in queue:
    for b,mask in out[a]:
        add = seen[a]&mask
        multi[b] |= (multi[a]&mask) | (seen[b]&add)
        seen[b] |= add
        indeg[b] -= 1
        if not indeg[b]:
            queue.append(b)
assert len(queue)==vertices
goal = sum(1<<x for x in range(N) if len({(x>>(4*i))&15 for i in range(4)})<4)
assert seen[t]==goal and seen[dead]==all_inputs^goal
assert not (multi[t] or multi[dead])
reads = [sum(k is not None and k//4==i for *_,k in edges) for i in range(2)]
print(vertices,"vertices and",len(edges),"edges before expanding guards, acyclic")
print(N,"inputs,",goal.bit_count(),"accepting, unique final path on every input")
print(deferred,"distinct outside rows use the second stage, selected reads",reads)

# Balanced allocation for every shift and every tested prefix width.
positions = 0
for D in range(2,35,2):
    for t in range(12):
        for shift in range(D):
            bank = {((i+shift)%D,i//D) for i in range(2**t)}
            assert len(bank) == 2**t
            assert all(j <= 2**t//D for _,j in bank)
            positions += len(bank)
print(positions,"node and slot assignments checked without splicing")

# Exact product bounds and Hamming ball estimates in the proof.
assert 65**64 < 4*64**64 and 4*63**128 < 64**128
inflate = Fraction(1)
for L in range(1,101):
    inflate *= 1 + Fraction(1,4**L)
    assert inflate <= 2-Fraction(1,4**L)
    assert sum((L-t)*2**t for t in range(L)) == 2**(L+1)-L-2
for b in range(1,1025):
    D = 2*b
    ball = sum(comb(D,d) for d in range(D//64+1))
    assert ball**4 <= 2**b
print("100 slot sums and correction products, 1024 Hamming ball bounds")
