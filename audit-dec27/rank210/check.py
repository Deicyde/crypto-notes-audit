"""Exact finite checks using plain integer counts. No numerical tolerances."""
from itertools import product, combinations


def small_minimum(p, n):
    N = p**n
    # Subtract the unique linear function taking the specified basis values.
    free = [j for j in range(N) if j not in {p**i for i in range(n)}]
    triples = [(a,b,sum(((a//p**i + b//p**i) % p)*p**i for i in range(n)))
               for a in range(N) for b in range(N)]
    low = N*N+1
    for vals in product(range(p), repeat=len(free)):
        f = [0]*N
        for i, x in zip(free, vals):
            f[i] = x
        q = sum((f[a]+f[b]-f[c]) % p != 0 for a,b,c in triples)
        if q:
            low = min(low,q)
    expected = 4 if N == 2 else 3*N-5-int(p == 2)
    assert low == expected
    print(f"F_{p}^{n}: {p**len(free)} reduced tables, minimum nonzero defect sum {low}.")


def binary_linear(images):
    xs = [0]
    for v in images:
        xs += [u^v for u in xs]
    return xs


def directions():
    G = range(8)
    linear = [binary_linear(bits) for bits in product(range(2), repeat=3)]
    for f in product(range(2), repeat=8):
        K = {h for h in G if all(f[t^h]^f[t] == f[h]^f[0] for t in G)}
        H = {h for h in G if all(f[t^h]^f[t] == f[h] for t in G)}
        assert all(x^y in K for x in K for y in K)
        assert H == (set() if f[0] else K)
        errors = [sum(x != y for x,y in zip(f,L)) for L in linear]
        if not f[0]:
            for L, e in zip(linear, errors):
                if e == min(errors):
                    assert all(L[x] == f[x] for x in H)
        if all(f):
            assert min(errors) == 4 and errors[0] == 8
    print("All 256 scalar F_2^3 maps passed the direction and mean-minimizer tests.")


def binary_rank(A):
    if not A:
        return 0
    return 2 if ((A&1)*((A>>3)&1) ^ ((A>>1)&1)*((A>>2)&1)) else 1


def normalized_spike():
    ranks = [binary_rank(x) for x in range(16)]
    G = range(16)
    f = [9 if x == 1 else 0 for x in G]  # 9 represents I_2
    rows = [[ranks[f[x]^f[y]^f[x^y]] for y in G] for x in G]
    count = sum(d > 0 for r in rows for d in r)
    assert count == 42 and sum(map(sum,rows)) == 84
    assert all(row.count(ranks[f[x]]) > 8 for x,row in enumerate(rows))
    assert all((2*sum(row)+16)//32 == ranks[f[x]] for x,row in enumerate(rows))
    best_mean, winners, best_peak = 33, 0, 3
    for images in product(G, repeat=4):
        L = binary_linear(images)
        v = [a^b for a,b in zip(L,f)]
        best_peak = min(best_peak,max(ranks[x] for x in v))
        for offset in G:
            score = sum(ranks[x^offset] for x in v)
            if score < best_mean:
                best_mean, winners = score, 0
            if score == best_mean:
                winners += 1
    assert (best_mean,winners,best_peak) == (2,1,1)
    print("Rank-two spike on F_2^4: 42 failed pairs, sum 84, unique affine minimum "
          "2/16 at zero, linear minimax 1 (zero has maximum 2).")


def balls():
    n = 6
    edges = list(combinations(range(n),2))
    for mask in range(1 << len(edges)):
        nb = [{a} for a in range(n)]
        for i,(a,b) in enumerate(edges):
            if mask & (1<<i):
                nb[a].add(b)
                nb[b].add(a)
        if 9*sum(map(len,nb)) > 5*n*n:
            for row in nb:
                if len(row) == max(map(len,nb)):
                    assert 3*len(set().union(*(nb[x] for x in row))) > 2*n
    print("All 32768 symmetric reflexive six-point relations passed the two-step ball test.")


for p, n in [(2,1),(3,1),(2,2),(5,1),(7,1),(2,3),(3,2)]:
    small_minimum(p,n)
directions()
normalized_spike()
balls()
