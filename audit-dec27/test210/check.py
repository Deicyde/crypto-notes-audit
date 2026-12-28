"""Exact counts for the signed fourth difference of a point indicator."""
from itertools import product, permutations
from collections import Counter

if not __debug__:
    raise SystemExit("Assertions must be enabled")

V = [(1, *b) for b in product(range(2), repeat=4)]
SIGNS = [(-1)**sum(v[1:]) for v in V]


def residual(rows, x, p):
    for i, v in rows:
        x = tuple((a - x[i]*b) % p for a, b in zip(x, v))
    return x


def extend(rows, x, p):
    x = residual(rows, x, p)
    i = next(i for i, a in enumerate(x) if a)
    u = pow(x[i], -1, p)
    return sorted(rows + [(i, tuple((a*u) % p for a in x))])


def kernel_flats(p):
    # Each flat is the set of labels in the span of a subset. Add one
    # outside vector at a time, recording a basis for each reached flat.
    todo = [frozenset()]
    basis = {todo[0]: []}
    for S in todo:
        rows = basis[S]
        for i, v in enumerate(V):
            if i in S:
                continue
            bigger = extend(rows, v, p)
            T = frozenset(j for j, w in enumerate(V) if not any(residual(bigger, w, p)))
            assert S < T and i in T
            if T not in basis:
                todo.append(T)
                basis[T] = bigger
            else:
                assert len(bigger) == len(basis[T])
    return {S: len(basis[S]) for S in todo}


def exact_polys(p):
    ranks = kernel_flats(p)
    counts, reject = {}, [0]*6
    scores = Counter()
    for S in sorted(ranks, key=len, reverse=True):
        poly = [int(i == 5-ranks[S]) for i in range(6)]
        for T, sup in counts.items():
            if S < T:
                poly = [a-b for a, b in zip(poly, sup)]
        counts[S] = poly
        signed = sum(SIGNS[i] for i in S)
        scores[abs(signed)] += 1
        if signed % p:
            reject = [a+b for a, b in zip(reject, poly)]
    totals = [sum(a) for a in zip(*counts.values())]
    assert totals == [0]*5+[1]
    print(f"p={p}  flats={len(counts)}  absolute signed totals={sorted(scores.items())}")
    print(f"  reject counts by powers N^0…N^5 = {reject}")
    return counts, reject, set(scores)


def evaluate(poly, N):
    return sum(a*N**i for i, a in enumerate(poly))


def max_minors(k):
    perms = list(permutations(range(k)))
    signs = [(-1)**sum(i > j for l, i in enumerate(t) for j in t[l+1:]) for t in perms]
    terms = [sum(1 << (i*k+j) for i, j in enumerate(t)) for t in perms]
    return max(abs(sum(s for s, t in zip(signs, terms) if (m & t) == t))
               for m in range(1 << (k*k)))


def brute(p, n, counts, reject):
    # No ranks, symbolic arithmetic or quotienting by symmetries. The
    # difference is computed by successive right-minus-left operations.
    G = list(product(range(p), repeat=n))
    N = len(G)
    add = [[G.index(tuple((a+b) % p for a, b in zip(x,y))) for y in G] for x in G]
    hist = Counter()
    bad = 0
    for x, *hs in product(range(N), repeat=5):
        points = [x]
        for h in hs:
            points = [z for a in points for z in (a, add[a][h])]
        values = [int(a == 0) for a in points]
        hist[frozenset(i for i, b in enumerate(values) if b)] += 1
        for _ in hs:
            values = [(b-a) % p for a,b in zip(values[::2], values[1::2])]
        bad += int(values[0] != 0)
    assert hist.keys() <= counts.keys()
    assert all(hist[S] == evaluate(poly, N) for S, poly in counts.items())
    assert bad == evaluate(reject, N)
    print(f"  direct p={p}, n={n}  rejections={bad}/{N**5}  realized kernels={len(hist)}")


def mixed(p, n, errors):
    """Measure cancellation, including repeated observations of one error."""
    G = list(product(range(p), repeat=n))
    N = len(G)
    add = [[G.index(tuple((a+b) % p for a,b in zip(x,y))) for y in G] for x in G]
    counts = Counter(errors)
    assert all(0 < a < p for a in errors)
    b = len(errors)
    A = sum(n*n for n in counts.values())
    C = sum(n*counts[-a % p] for a,n in counts.items())
    m1 = m2 = m3 = cancel = bad = 0
    for x, *hs in product(range(N),repeat=5):
        points = [x]
        for h in hs:
            points = [z for a in points for z in (a,add[a][h])]
        signed = [(s*errors[y]) % p for s,y in zip(SIGNS,points) if y < b]
        m = len(signed)
        k = sum((v+w) % p == 0 for i,v in enumerate(signed) for w in signed[:i])
        z = int(sum(signed) % p != 0)
        pairs = m*(m-1)//2
        triples = m*(m-1)*(m-2)//6
        assert m <= z + pairs + k <= m + 4*triples
        m1 += m
        m2 += pairs
        m3 += triples
        cancel += k
        bad += z
    assert (m1,m2,m3) == (16*b*N**4,120*b*b*N**3,560*b**3*N**2)
    assert cancel == (64*A+56*C)*N**3
    assert 0 <= bad + m2 + cancel - m1 <= 2240*b**3*N**2
    print(f"Mixed p={p}, n={n}, errors={errors}, cancel pairs={cancel}, rejections={bad}/{N**5}")


def expansion():
    # Direct differences of an impulse at every translated base point.
    # For p=5, use two deterministic auxiliary tuples per target tuple.
    for p in (2,3,5):
        checked = rejected_four = 0
        for k in range(1,5):
            rows = list(product(range(p),repeat=k))
            def direct(h):
                values = [int(x == 0) for x in range(p)]
                for a in h:
                    values = [(values[(x+a)%p]-values[x]) % p for x in range(p)]
                return values
            diffs = {h:direct(h) for h in rows}
            for h in rows:
                draws = rows if p <= 3 else [tuple([0]*k),tuple((v+1)%p for v in h)]
                for v in draws:
                    terms = [((-1)**sum(mask),sum(a*b for a,b in zip(h,mask)),
                              diffs[tuple((u-a*b)%p for u,a,b in zip(v,h,mask))])
                             for mask in product(range(2),repeat=k)]
                    for x in range(p):
                        z = sum(s*D[(x+y)%p] for s,y,D in terms) % p
                        assert z == diffs[h][x]
                        checked += 1
                        rejected_four += int(k == 4 and z != 0)
            if p >= 3 and k == 1:
                assert diffs[(1,)][0] != -diffs[(1,)][0] % p
        if p == 5:
            assert rejected_four > 0
        print(f"Expansion p={p}, checks={checked}, nonzero order-four checks={rejected_four}")


def main():
    expansion()
    mixed(3,2,[1,2,1])
    mixed(5,1,[1,1])
    mixed(7,1,[1,2,6,5])
    minors = [max_minors(k) for k in range(1, 5)]
    assert minors == [1,1,2,3]
    print("Maximal binary determinant magnitudes, k=1…4", minors)
    for p in [2,3,5,7]:
        counts, reject, magnitudes = exact_polys(p)
        if p >= 5:
            assert magnitudes == {0,1,2,3,4,6}
        want = {2:[1024,-1920,1120,-240,16,0],3:[972,-1656,852,-184,16,0]}
        assert reject == want.get(p,[1220,-1968,916,-184,16,0])
        for n in {2:[0,3,4],3:[2],5:[1],7:[1]}[p]:
            brute(p,n,counts,reject)
        n = 1
        while p**n <= 1024:
            n += 1
        N = p**n
        B = evaluate(reject,N)
        assert 0 < 64*B < N**5
        assert 12*N**4 <= B <= 16*N**4
        assert 0 <= B-16*N**4+(240 if p == 2 else 184)*N**3 <= 2240*N**2
        assert all(evaluate(poly,N) >= 0 for poly in counts.values())
        print(f"  high acceptance p={p}, n={n}  rejections={B}/{N**5}, distance=1/{N}")


if __name__ == '__main__':
    main()
