"""Integer polynomials, ordinary signed minors and Hall allocations are computed separately."""
from itertools import combinations, product, permutations, combinations_with_replacement
from functools import lru_cache
from math import prod

if not __debug__:
    raise SystemExit('Assertions required')


def subsets(n):
    return [s for k in range(n+1) for s in combinations(range(n), k)]


@lru_cache(None)
def det(mat):
    n = len(mat)
    return sum((-1)**sum(p[i] > p[j] for j in range(n) for i in range(j))
               * prod(mat[i][p[i]] for i in range(n)) for p in permutations(range(n)))


def polynomial(rows):
    p = {():1}
    for a in rows:
        q = {}
        for i,c in enumerate(a):
            if c:
                for u,v in p.items():
                    d = tuple(sorted(u+(i,)))
                    q[d] = q.get(d,0)+v*c
        p = {u:v for u,v in q.items() if v}
    return p


def hall_targets(A,b,n):
    restrictions = []
    for S in subsets(len(A)):
        N = {i for i in range(n) if any(A[j][i] for j in S)}
        restrictions.append((N,sum(b[j] for j in S)))
    return {d for d in combinations_with_replacement(range(n),sum(b))
            if all(sum(i in N for i in d) >= r for N,r in restrictions)}


def data(A,b,n):
    m = len(A)
    allowed = hall_targets(A,b,n)
    witnesses = {}
    for J in subsets(m):
        p = polynomial([row for j,row in enumerate(A) for _ in range(b[j]-(j in J))])
        for I in combinations(range(n),len(J)):
            M = tuple(tuple(A[j][i] for i in I) for j in J)
            if det(M):
                witnesses.setdefault(J,set()).update(tuple(sorted(d+I)) for d in p)
    for avoid in range(-1,m):
        union = set().union(*(v for J,v in witnesses.items() if avoid not in J))
        assert union == allowed,(A,b,avoid,union^allowed)
    return allowed,witnesses


def exhaustive():
    count = targets = choices = 0
    for m,n,l in [(0,0,1),(0,2,1),(1,0,2),(2,1,2),(1,3,3),(2,2,3),(2,3,2),(3,2,2),(3,3,1)]:
        for entries in product((-1,0,1),repeat=m*n):
            A = [entries[i*n:(i+1)*n] for i in range(m)]
            for b in product(range(1,l+1),repeat=m):
                allowed,_ = data(A,b,n)
                count += 1
                targets += len(allowed)*(m+1)
                choices += m+1
    print('All ternary matrices in the stated ranges | instances',count,
          'protected or unrestricted supports',choices,'successful target tests',targets)


def blocks():
    A = [(1,1,0,0),(1,-1,0,0),(1,0,1,1),(1,0,1,-1)]
    for extra in (False,True):
        mat = A+([(0,1,0,0),(0,0,1,0),(0,0,0,1)] if extra else [])
        counts = (1,)*len(mat)
        allowed, witnesses = data(mat,counts,4)
        e = (1,2,3) if extra else ()
        pure = tuple(sorted(e+(0,0,0,0)))
        full = tuple(sorted(e+(0,1,2,3)))
        assert pure in allowed and full in allowed
        sizes = lambda t: sorted({sum(i<4 for i in J) for J in witnesses if t in witnesses[J]})
        assert max(sizes(pure)) <= 1 < min(sizes(full))
        for avoid in range(-1,len(mat)):
            for i,j in product((0,1),(2,3)):
                if avoid in (i,j):
                    continue
                assert witnesses[()] | witnesses[(i,j)] == allowed
                assert allowed-{pure} <= witnesses[(i,j)]
        print('Block | rows',len(mat),'targets',len(allowed),'first four row counts',
              sizes(pure),sizes(full),'minimum menus 2')
    # Protect first or second. Only the complementary row can be removed.
    pair = [(1,2),(3,-6)]
    assert (0,1) not in polynomial(pair)
    vals = [{polynomial([pair[j]])[(1-i,)] for i in (0,1) if pair[1-j][i]} for j in (0,1)]
    assert vals == [{1,2},{3,-6}]
    print('Protecting one row | nonzero xy coefficients',*(sorted(v) for v in vals))
    # Two protected rows would force the empty minor. That output loses xy.
    allowed,w = data([(1,1),(1,-1)],(1,1),2)
    assert (0,1) in allowed and (0,1) not in w[()]
    print('Two simultaneous protected rows | lost balanced exponent on the 2 by 2 block')


if __name__ == '__main__':
    exhaustive()
    blocks()
