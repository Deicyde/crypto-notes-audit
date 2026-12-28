"""Independent exact count and full finite tests of the stable-family witness."""
from itertools import combinations, product, permutations
from collections import Counter
from math import comb

def count(n):
    # Binary Taylor plus idempotence is equivalent to commutativity.
    # Count fixed operations under each permutation by pair orbits.
    X = range(n)
    fixed = []
    for pi in permutations(X):
        pairs = set(combinations(X, 2))
        choices = 1
        while pairs:
            first = curr = min(pairs)
            f = tuple(X)
            while True:
                pairs.remove(curr)
                curr = tuple(sorted(pi[i] for i in curr))
                f = tuple(pi[j] for j in f)
                if curr == first:
                    break
            choices *= sum(i == f[i] for i in X)
        fixed.append(choices)
    assert sum(fixed)%len(fixed) == 0
    print("size",n,"fixed counts",fixed)
    return fixed[0],sum(fixed)//len(fixed)

sizes = [count(n) for n in range(1,4)]
assert sizes == [(1,1),(2,1),(27,7)]
counts = [2**3 * 3**9, sum(comb(3,i+1)*t[0] for i,t in enumerate(sizes)),
          sum(t[1] for t in sizes)]
K = 2*16**6
N = max(2**3,3*3)
levels = [K+N*x for x in counts]
assert levels == [34971608,33554756,33554513]
print("counts",counts,"levels",levels,"gap",levels[0]-levels[1])

D = range(3)
def project(r,T):
    return tuple(r[i] for i in T)

def check(k):
    n = k+1
    pads = (0,)*(k-2)
    rows = list(product(D,repeat=n))
    def legal(x):
        return (x[-3] == 2) == (x[-2] == 2)
    def selected(x):
        a,b,c = x[-3:]
        return legal(x) and (any(x[:-3]) or ((a or c == 0) and (b or c == 1)))
    chosen = [x for x in rows if selected(x)]
    scopes = [t for h in range(n) for t in combinations(range(n),h)]
    AB = tuple(range(k))
    z = (0,)*k
    projections = {t:{project(x,t) for x in chosen} for t in scopes}
    assert z not in projections[AB]
    projections[AB].add(z)
    for T,X in projections.items():
        for U,Y in projections.items():
            if set(U) <= set(T):
                assert {project(x,tuple(T.index(i) for i in U)) for x in X} == Y
        if n-3 in T and n-2 in T:
            assert all((x[T.index(n-3)]==2)==(x[T.index(n-2)]==2) for x in X)
        if len(T)==1:
            assert len(X)==3
        assert all(tuple(map(max,x,y)) in X for x in X for y in X)
    # Every ordinary tuple has a selected one-row witness.
    # Expand the signed witness for the extra tuple into actual rows.
    for p in [2,3]:
        table = [pads+(0,0,0)]+[pads+(1,0,0)]*(p-1)+[pads+(1,0,1)]
        for T in scopes:
            freqs = Counter(project(x,T) for x in table)
            support = {x for x,m in freqs.items() if m%p}
            assert support <= projections[T]
            if T == AB:
                assert support == {z}
    extensions = [x for x in rows if all(project(x,T) in X for T,X in projections.items())]
    assert extensions == chosen
    assert not any(project(x,AB)==z for x in extensions)
    assert all(legal(z+(c,)) for c in D)
    print("k",k,"scopes",len(scopes),"tuples",sum(map(len,projections.values())),
          "compatible full rows",len(extensions),"extensions of zero target",0)
for k in range(2,6):
    check(k)
