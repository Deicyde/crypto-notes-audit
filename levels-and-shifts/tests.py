"""Exact tests for Note 141. Python 3.10+, standard library only."""
from itertools import combinations, permutations, product
from math import comb

def tables(n):
    """Enumerate idempotent binary tables and check both Taylor identities."""
    X = range(n)
    pairs = list(product(X, repeat=2))
    off = [(a,b) for a,b in pairs if a != b]
    eligible = []
    for values in product(X,repeat=len(off)):
        op = {(x,x): x for x in X}
        op.update(zip(off,values))
        masks = list(product((0,1),repeat=2))
        sig = {t: tuple(op[xy[t[0]],xy[t[1]]] for xy in pairs) for t in masks}
        if all(any(t[i]!=u[i] and sig[t]==sig[u] for t,u in combinations(masks,2)) for i in range(2)):
            eligible.append(op)
    def canonical(op):
        return min(tuple(perm[op[perm.index(a),perm.index(b)]] for a,b in pairs)
                   for perm in permutations(X))
    return len(eligible), len({canonical(op) for op in eligible})

def levels():
    reps = [tables(n) for n in range(1,4)]
    assert reps == [(1,1),(2,1),(27,7)]
    M = sum(comb(3,n)*a for n,(a,b) in enumerate(reps,1))
    H = sum(b for a,b in reps)
    L = 2**3 * 3**(3**2)
    K, N = 2*(2**3*2)**6, max(2**3,3*3)
    print('binary Taylor algebras by size, (labelled, isomorphism classes):', reps)
    print('K, N:',K,N)
    for name,c in [('upstream',L),('paper',M),('profiles',H)]:
        print(f'{name}: count={c}, level={K+N*c}')
    assert [K+N*c for c in (L,M,H)] == [34971608,33554756,33554513]

def add(row, other, scale, p):
    """Add a scalar multiple, in place, to a sparse vector."""
    for j, v in other.items():
        w = (row.get(j,0)+scale*v)%p
        if w: row[j] = w
        else: row.pop(j,None)

def echelon(rows,p):
    pivots = {}
    for r in rows:
        r = r.copy()
        while r:
            j = min(r)
            if j in pivots:
                add(r,pivots[j],-r[j],p)
            else:
                inv = pow(r[j],-1,p)
                pivots[j] = {i:(v*inv)%p for i,v in r.items()}
                break
    return pivots

def test(Z, scopes, n, q, k, p):
    """Return every tuple whose unit vector can occur on its scope.
    Scope and value assignments are tuples of (variable, value) pairs.
    Eliminated variables have coefficient zero, including missing parents.
    """
    flat = [z for S in scopes for z in Z[S]]
    col = {z:i for i,z in enumerate(flat)}
    def equations():
        for S in scopes:
            if len(S)==k: continue
            for x in product(range(q),repeat=len(S)):
                y = tuple(zip(S,x))
                for v in range(n):
                    if v in S: continue
                    row = {col[y]:p-1} if y in col else {}
                    for a in range(q):
                        z = tuple(sorted((*y,(v,a))))
                        if z in col: row[col[z]]=1
                    yield row
    # Homogeneous marginal equations give each column as a linear form
    # in free parameters. The opposite sign in back substitution is essential.
    basis = echelon(equations(),p)
    form = {}
    for j in reversed(range(len(flat))):
        form[j] = {}
        if j not in basis:
            form[j] = {j:1}
        else:
            for i, v in basis[j].items():
                if i!=j: add(form[j],form[i],-v,p)
    keep = set()
    for S in scopes:
        # delta_z is attainable iff the form for z is independent of all
        # the other forms on that same set of variables.
        block = [form[col[z]] for z in Z[S]]
        rank = len(echelon(block,p))
        for i,z in enumerate(Z[S]):
            if len(echelon(block[:i]+block[i+1:],p)) < rank:
                keep.add(z)
    return keep

def run(n,q,k,primes,legal):
    scopes = [S for j in range(min(n,k)+1) for S in combinations(range(n),j)]
    Z = {S:[tuple(zip(S,x)) for x in product(range(q),repeat=len(S)) if legal(dict(zip(S,x)))] for S in scopes}
    counts = [sum(map(len,Z.values()))]
    while True:
        ok = set(z for Y in Z.values() for z in Y)
        for p in primes:
            ok.intersection_update(test(Z,scopes,n,q,k,p))
        counts.append(len(ok))
        if counts[-1] == counts[-2]:
            return counts,ok
        Z = {S:[z for z in Z[S] if z in ok] for S in scopes}

def fano():
    # Python variables 0 through 6 correspond to nonzero vectors 1 through 7.
    lines = [S for S in combinations(range(7),3) if (S[0]+1)^(S[1]+1)^(S[2]+1)==0]
    assert len(lines)==7 and all(sum(v in S for S in lines)==3 for v in range(7))
    def legal(a):
        return all(sum(a[v] for v in S)==1 for S in lines if all(v in a for v in S))
    assert not any(legal(dict(enumerate(x))) for x in product((0,1),repeat=7))
    print('Fano lines:', [''.join(str(v+1) for v in S) for S in lines])
    print('Fano solutions among 128 full assignments: 0')
    for k,primes in [(3,[2]),(3,[3]),(3,[2,3]),(4,[2])]:
        counts,ok = run(7,2,k,primes,legal)
        print(f'Fano k={k}, primes={primes}, counts={counts}')
        if (k,primes)==(3,[2]):
            expected = {tuple(zip(S,x)) for j in range(4) for S in combinations(range(7),j)
                        for x in product((0,1),repeat=j) if sum(x)<=1 and legal(dict(zip(S,x)))}
            assert expected==ok and counts==[344,211,211]
            for z in ok:
                assert any(all(1-((s&(i+1)).bit_count()%2)==a for i,a in z) for s in range(8))
        else:
            assert not ok
            if k==3: assert counts==[344,0,0]

def others():
    for k in [1,2,3]:
        for ps in [[],[2]]:
            counts,ok = run(1,1,k,ps,lambda a: not a)
            assert bool(ok)==(not ps)
            print(f'empty unary, q=1, k={k}, primes={ps}, counts={counts}')
    # x => y => z => not x, and not x => u => v => x
    forbidden = [(0,1,1,0),(1,2,1,0),(2,0,1,1),
                 (0,3,0,0),(3,4,1,0),(4,0,1,0)]
    def legal(a):
        return all((a.get(i),a.get(j))!=(s,t) for i,j,s,t in forbidden)
    assert not any(legal(dict(enumerate(x))) for x in product((0,1),repeat=5))
    for k in (2,3):
        counts,ok = run(5,2,k,[2,3,5],legal)
        print(f'2-SAT k={k}, primes=[2,3,5], counts={counts}')
        assert bool(ok)==(k==2)

if __name__ == '__main__':
    if not __debug__: raise SystemExit('Enable assertions')
    levels()
    fano()
    others()
