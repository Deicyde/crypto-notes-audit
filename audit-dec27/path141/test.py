"""Check all projected signed counts and all active-window rows at small sizes."""
from itertools import product, combinations
from collections import Counter
D = range(3)
edges = {(0,0),(0,1),(1,2),(2,2)}
def left(x,s): return (x == 0) == (s != 2)
def tie(x,s): return s == 2 or (s == 0) == (x == 0)
def right(x,s): return x != 0 or s != 0
def restrictions(k):
    # Leaves indexed from zero, state for the second leaf is k.
    s = lambda i: k+i-1
    return ([(0,s(1),left),(k-1,s(k-2),right)]
            + [(i,s(i),tie) for i in range(1,k-1)]
            + [(s(i),s(i+1),lambda a,b:(a,b) in edges) for i in range(1,k-2)])
def solve(x):
    first = next(i for i,u in enumerate(x) if u)
    return x+tuple((i>=first)+(i>first) for i in range(1,len(x)-1))
def project(row,scope): return tuple(row[j] for j in scope)
for op in [left,tie,right,lambda a,b:(a,b) in edges]:
    pairs = [p for p in product(D,repeat=2) if op(*p)]
    assert all(op(max(x,y),max(b,c)) for (x,b),(y,c) in product(pairs,repeat=2))
for k in range(3,8):
    rules = restrictions(k)
    leaves = tuple(range(k))
    zero = (0,)*k
    solutions = [solve(x) for x in product(D,repeat=k) if any(x)]
    assert all(all(test(row[i],row[j]) for i,j,test in rules) for row in solutions)
    assert all(set(row[i] for row in solutions)==set(D) for i in range(2*k-2))
    # Independent dynamic count by following every possible state path.
    for x in product(D,repeat=k):
        ways = [int(left(x[0],s) and tie(x[1],s)) for s in D]
        for i in range(2,k-1):
            ways = [sum(ways[b] for b in D if (b,a) in edges and tie(x[i],a)) for a in D]
        assert sum(ways[a] for a in D if right(x[-1],a))==int(any(x))
    signed = Counter()
    for x in product(range(2),repeat=k):
        sign = (-1)**sum(x)
        signed[x+(0,)*(k-2)] += sign
        if any(x): signed[solve(x)] -= sign
    signed = {row:a for row,a in signed.items() if a}
    assert sum(signed.values())==1
    scopes = 0
    binary = [solve(x) for x in product(range(2),repeat=k) if any(x)]
    for j in range(k+1):
        for scope in combinations(range(2*k-2),j):
            scopes += 1
            counts = Counter()
            for row,weight in signed.items(): counts[project(row,scope)] += weight
            support = {u for u,a in counts.items() if a}
            if scope == leaves:
                assert support=={zero} and counts[zero]==1
            else:
                assert support.issubset({project(row,scope) for row in binary})
    # Compute the partial solutions from the actual binary constraints. One
    # more variable at a time, there is at most one legal next entry. With
    # all previous pins zero it must be zero or the row is already impossible.
    window = leaves
    for state in range(k,2*k-2):
        larger = window+(state,)
        active = [(larger.index(i),larger.index(j),op) for i,j,op in rules if i in larger and j in larger]
        assert len(larger)==k+1
        for x in product(D,repeat=k):
            legal = [s for s in D if all(op((x+(s,))[i],(x+(s,))[j]) for i,j,op in active)]
            assert len(legal)<=1
            if x==zero: assert legal==([] if state==2*k-3 else [0])
        window = (state,)+leaves[1:]
    print('level',k,'solutions',len(solutions),'signed rows',len(signed),'scopes',scopes,'window inputs',(k-2)*3**k)
