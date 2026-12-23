"""Finite checks for locality, the parity obstruction and the two graph families.
Python 3.10+, standard library. All subsets are integer bitmasks.
"""
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import cache
from math import comb

if not __debug__:
    raise RuntimeError("Please run with assertions enabled.")


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask -= b


def stars(m, n):
    return [sum(1 << (i*n+j) for j in range(n)) for i in range(m)] + [
            sum(1 << (i*n+j) for i in range(m)) for j in range(n)]


def matchings(m, n):
    for k in range(min(m, n)+1):
        for rows in combinations(range(m), k):
            for cols in permutations(range(n), k):
                yield sum(1 << (i*n+j) for i,j in zip(rows, cols))


def affine():
    # With zero constant, empty and singleton evaluations force a 0/1 mask.
    # Complement covers the case of constant 1.
    m = n = 4
    st = stars(m,n)
    family = list(matchings(m,n))
    for p in (3,5):
        count = 0
        for s in range(1 << (m*n)):
            boolean = all((s & mu).bit_count() % p < 2 for mu in family)
            assert boolean == any(s & ~t == 0 for t in st)
            count += boolean
        print(f"{m}x{n}, F_{p}: all 65536 supports, {count} Boolean with zero constant, exactly the star subsets")


def rank(rows):
    pivots = {}
    for x in rows:
        while x:
            i = x.bit_length()-1
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def local(m, n, p, triples):
    assert m >= n >= 5 and (m-n) % p == 0
    st = stars(m,n)

    @cache
    def distribution(mu):
        I = [i for i in range(m) if not (mu & st[i])]
        J = [j for j in range(n) if not (mu & st[m+j])]
        assert I and J
        weights = [(mu,1-len(I))]
        for i,j in product(I,J):
            weight = (2-len(I) if (i,j)==(I[0],J[0]) else int(i==I[0] or j==J[0]))
            if weight:
                weights.append((mu | (1 << (i*n+j)), weight))
        assert sum(w for _,w in weights) % p == 1
        assert all(sum(w for nu,w in weights if not (nu & star)) % p == 0 for star in st)

    def covers(W,mu=0):
        # Enumerate the distinct local views that cover W, with no other edges.
        free = [u for u in W if not (st[u] & mu)]
        if not free:
            yield mu
            return
        for e in bits(st[free[0]]):
            i,j = divmod(e,n)
            if not mu & (st[i] | st[m+j]):
                yield from covers(W,mu | (1 << e))

    tables = {}
    total = 0
    for d in range(5):
        for W in combinations(range(m+n),d):
            views = list(covers(W))
            assert views and len(views)==len(set(views))
            total += len(views)
            for mu in views:
                distribution(mu)
            support = 0
            parities = {0:0}
            for u in W:
                support |= st[u]
                parities.update({s^st[u]:b^1 for s,b in parities.items()})
            # Exact affine dimension, found from all actual covered local views.
            # Every constant-parity mask on the visible cells belongs to this span.
            nullity = support.bit_count()-rank(mu^views[0] for mu in views)
            assert len(parities)==1 << nullity==1 << d
            for s,b in parities.items():
                assert all((mu & s).bit_count()%2==b for mu in views)
            tables[sum(1 << u for u in W)] = parities
    print(f"{m}x{n}, F_{p}: {len(tables)} center sets of size 0..4, {total} covered views, "
          f"{distribution.cache_info().currsize} distinct signed extensions, parity nullspaces exact")
    if not triples:
        return
    options = [(0,0)]  # a missing edge, or a constant without a chosen center
    for u,t in enumerate(st):
        for size in range(t.bit_count()//2+1):
            for chosen in combinations(bits(t), size):
                options.append((1 << u, sum(1 << j for j in chosen)))
    checked = feasible = 0
    for (u,x),(v,y),(w,z) in combinations_with_replacement(options,3):
        checked += 1
        mask = x^y^z
        b = tables[u|v|w].get(mask)
        if b is None:
            continue
        feasible += 1
        assert any(not ((x|y|z) & ~t) and (t if b else 0)==mask for t in st)
    assert checked==comb(len(options)+2,3)
    print(f"{checked} normalized triples, {feasible} locally feasible, every feasible union lies in one star")


def grid(m, n, split):
    N = m
    side = 2 if split else 1
    def a(i,j):
        return side*(i*N+j)
    def b(i,j):
        return a(i,j)+side-1
    V = side*N*N
    edges = []
    for i,j in product(range(N), repeat=2):
        if split:
            edges.append((a(i,j),b(i,j)))
        if i+1<N:
            edges.append((b(i,j),a(i+1,j)))
        if j+1<N:
            edges.append((b(i,j),a(i,j+1)))
    ids = {e:i for i,e in enumerate(edges)}
    assert len(ids)==len(edges)
    inc = [[] for _ in range(V)]
    for e,(u,v) in enumerate(edges):
        inc[u].append((e,1))
        inc[v].append((e,-1))
    assert max(map(len,inc))==(3 if split else 4)
    charge = [0]*V
    for i in range(m):
        charge[a(i,0)] += 1
    for j in range(n):
        charge[b(N-1,j)] -= 1
    assert sum(charge)%2==1
    clauses = 0
    for z,incident in enumerate(inc):
        for values in product((0,1), repeat=len(incident)):
            defect = sum(x*direction for x,(_,direction) in zip(values,incident)) - charge[z]
            if defect%2:
                clauses += 1
                if not split:
                    assert abs(defect)==1
    routes = []
    for i,j in product(range(m),range(n)):
        path = [a(i,0)]
        for row,col in [(i,t) for t in range(j+1)] + [(t,j) for t in range(i+1,N)]:
            if path[-1]!=a(row,col):
                path.append(a(row,col))
            if split:
                path.append(b(row,col))
        assert path[-1]==b(N-1,j)
        routes.append(sum(1 << ids[u,v] for u,v in zip(path,path[1:])))
    star = stars(m,n)
    labels = [sum(1 << e for e,_ in adj) for adj in inc]
    W = []
    for z in range(V):
        i,j = divmod(z//side,N)
        W.append((star[i] if i<m else 0,star[m+j] if j<n else 0))
    # Check all local view tables independently. The actual degree of each
    # edge bit is one if its paths never overlap and at most two otherwise.
    seen = [dict() for _ in inc]
    twice = 0
    count = 0
    for mu in matchings(m,n):
        count += 1
        used = double = flow = 0
        for cell in bits(mu):
            route = routes[cell]
            assert not double & route
            double |= used & route
            used |= route
            flow ^= route
        assert flow==used^double
        twice |= double
        for z,(r,c) in enumerate(W):
            local = flow & labels[z]
            key = mu & (r|c)
            assert seen[z].setdefault(key,local)==local
            if (not r or r & mu) and (not c or c & mu):
                assert (local.bit_count()-charge[z])%2==0
            if not split:
                i,j = divmod(z,N)
                expected = charge[z] - int(j==0 and i<m and not r & mu) + int(i==N-1 and j<n and not c & mu)
                assert sum(sign for e,sign in inc[z] if flow>>e & 1)==expected
    assert bool(twice)==split
    print(f"{'split' if split else 'ordinary'} {N}x{N} grid: {V} vertices, {len(edges)} edges, {clauses} clauses, "
          f"{count} partial matchings, {twice.bit_count()} edge bits with two disjoint routes")


def crossing():
    edges = list(product(range(3),range(3,6)))
    independent = [(e,f) for e,f in combinations(edges,2) if set(e).isdisjoint(f)]
    assert len(independent)==18
    for e in edges:
        others = [f for f in edges if set(e).isdisjoint(f)]
        assert len(others)==4
        for u in range(6):
            # Moving all copies of one vertex contributes an even number of crossings.
            assert sum(u in f for f in others)==(0 if u in e else 2)
    for order in permutations(range(6)):
        def crosses(e,f):
            x,y = sorted(map(order.index,e))
            return sum(x<order.index(v)<y for v in f)==1
        assert sum(crosses(e,f) for e,f in independent)%2==1
    print("K3,3: all 720 convex orders have odd independent crossings; each complementary edge set is a 4-cycle")


if __name__=="__main__":
    affine()
    local(5,5,3,True)
    local(8,5,3,False)
    for split in (False,True):
        grid(8,5,split)
    crossing()
    p,q,s=3,2,1
    n=(7*q*(p+2)**s)**6
    m,N=n+p**s,2*n
    assert n<(7*q*(p+2)**(s+1))**6 and m<=N and (m-n)%p==0 and (m-n)%q==1
    print(f"Parameters meeting the board cutoff: p={p}, q={q}, s={s}, n={n}, m={m}, N={N}, "
          f"degree 1 requires at least {(n*n+53)//54} degree-four vertices")
