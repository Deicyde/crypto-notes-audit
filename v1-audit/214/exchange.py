"""Check a cofactor identity on all ordinary splits, including repeated rows."""
from itertools import product, permutations, combinations
from functools import lru_cache
from collections import Counter

if not __debug__:
    raise RuntimeError("Run without -O")


@lru_cache(None)
def det(M):
    if not M:
        return 1
    return sum((-1)**j * x * det(tuple(row[:j]+row[j+1:] for row in M[1:]))
               for j,x in enumerate(M[0]))


@lru_cache(None)
def per(M):
    from math import prod
    return sum(prod(row[j] for row,j in zip(M,p)) for p in permutations(range(len(M))))


def trial(M):
    n = len(M)
    full = tuple(range(n))
    allsets = [list(combinations(full,k)) for k in range(n+1)]
    def sub(rows,cols):
        return tuple(tuple(M[i][j] for j in cols) for i in rows)
    def rest(s):
        return tuple(i for i in full if i not in s)
    def omit(t,e):
        return tuple(x for x in t if x!=e)
    match = any(all(M[i][j] for i,j in enumerate(p)) for p in permutations(full))
    valid = set()
    for block in allsets:
        for D,I in product(block,repeat=2):
            if det(sub(D,I))*per(sub(rest(D),rest(I))):
                valid.add((D,I))
    assert bool(valid)==match
    stats = Counter()
    for D,I in valid:
        E,H = rest(D),rest(I)
        for d in D:
            L = omit(D,d)
            def byrow(e):
                return det(sub((e,)+L,I))
            z = byrow(d)*per(sub(E,H))
            assert z
            lhs = {}
            rhs = {}
            for j,i in enumerate(I):
                small = omit(I,i)
                term = (-1)**j*det(sub(L,small))*per(sub((d,)+E,(i,)+H))
                assert bool(term)==((L,small) in valid)
                lhs[i] = term
            for e in E:
                term = byrow(e)*per(sub((d,)+omit(E,e),H))
                assert bool(term)==((tuple(sorted((e,)+L)),I) in valid)
                rhs[e] = term
            assert sum(lhs.values())==z+sum(rhs.values())
            same = [e for e in E if M[e]==M[d]]
            assert all(rhs[e]==z for e in same)
            others = [x for e,x in rhs.items() if e not in same]
            assert sum(lhs.values())-sum(others)==(1+len(same))*z
            assert any(lhs.values()) or any(others)
            tag = 'both' if any(lhs.values()) and any(others) else 'shrink only' if any(lhs.values()) else 'swap only'
            stats[tag]+=1
            if same:
                stats['duplicate present']+=1
    return len(valid),stats


total = good = 0
checks = Counter()
for n in range(4):
    for entries in product((-1,0,1),repeat=n*n):
        M = tuple(tuple(entries[n*i:n*i+n]) for i in range(n))
        splits,stats = trial(M)
        total += 1
        good += splits
        checks.update(stats)
print(total, "matrices,", good, "successful splits")
print("marked rows in determinant",sorted(checks.items()))
for a, b in [((1,-1,0),(1,1,1)),((1,0,0),(0,1,1))]:
    M = (a,b,b)
    assert a[0] and b[1] and b[2] and a[0]*per((b[1:],b[1:]))!=0
    print("rows", M, "full permanent",per(M),"swap product", b[0]*per((a[1:],b[1:])))
