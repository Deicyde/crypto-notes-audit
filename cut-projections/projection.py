"""Finite checks for Projection.md. Standard library only, assertions enabled."""
from collections import Counter
from functools import reduce
from itertools import product
from operator import and_, or_

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def bits(mask):
    return [i for i in range(mask.bit_length()) if mask >> i & 1]


def layer(n, s):
    return [S for S in range(1 << n) if S.bit_count() == s]


def closure_test():
    # On all assignments of size s, b has zeros closed under adjacent unions.
    # Dually d has ones closed under adjacent intersections. Test every pair
    # of such bit patterns with b <= d, without assuming graph realizability.
    total = active = 0
    for n in range(2, 7):
        for s in range(1, n):
            L = layer(n, s)
            full = (1 << len(L)) - 1
            upper = [sum(1 << i for i, S in enumerate(L) if S & T == S)
                     for T in layer(n, s + 1)]
            lower = [sum(1 << i for i, S in enumerate(L) if S & U == U)
                     for U in layer(n, s - 1)]
            # In each top neighborhood, at most one zero or all zeros.
            bs = [b for b in range(full + 1)
                  if all((b & t).bit_count() in (0, s, s + 1) for t in upper)]
            # In each bottom neighborhood, at most one one or all ones.
            ds = [d for d in range(full + 1)
                  if all((d & u).bit_count() in (0, 1, n-s+1) for u in lower)]
            columns = {sum(1 << i for i, S in enumerate(L) if S >> x & 1)
                       for x in range(n)}
            pairs = [(b,d) for b in bs for d in ds if b & ~d == 0]
            critical = {(b,d) for b,d in pairs if b and d != full}
            assert critical == {(x,x) for x in columns}
            total += len(pairs)
            active += len(critical)
    print(f"All interior layers for n=2..6: {total} nested pairs of closed patterns.")
    print(f"All {active} pairs with b nonempty and d not full are variable projections.")


def weight(A, B, edges):
    assert not A & B
    return sum(w for u,v,w in edges if
               ((A >> u & 1) and (B >> v & 1)) or ((A >> v & 1) and (B >> u & 1)))


def check_network(n, r, edges, a, stats):
    """Enumerate actual cuts. Vertices ordered as variables, auxiliaries, 0, 1."""
    zero, one = n + r, n + r + 1
    universe = (1 << (one + 1)) - 1
    h = n // 2
    costs, opts, B, D = {}, {}, {}, {}
    for S in range(1 << n):
        cuts = [S | (A << n) | (1 << one) for A in range(1 << r)]
        vals = [weight(C, universe ^ C, edges) for C in cuts]
        costs[S] = min(vals)
        opts[S] = {C for C, v in zip(cuts,vals) if v == costs[S]}
        B[S] = reduce(and_, opts[S])
        D[S] = reduce(or_, opts[S])
        assert B[S] in opts[S] and D[S] in opts[S]
        j = S.bit_count()
        assert 2*(costs[S]-costs[0]) == j*(n-j)+(j+a)%2-a
    assert costs[0] >= (h-a)**2 // 2
    stats["sharp"] += int(costs[0] == (h-a)**2 // 2)
    for s in range(1, n):
        if s % 2 != a:
            continue
        L = layer(n,s)
        fixed_zero = universe ^ reduce(or_, (B[S] for S in L))
        fixed_one = reduce(and_, (D[S] for S in L)) & ~fixed_zero
        assert fixed_zero >> zero & 1 and fixed_one >> one & 1
        owners = [0]*n
        for v in bits(universe ^ (fixed_zero | fixed_one)):
            candidates = [x for x in range(n) if all(
                (B[S] >> v & 1) == (D[S] >> v & 1) == (S >> x & 1) for S in L)]
            assert len(candidates) == 1
            owners[candidates[0]] |= 1 << v
        for x, V in enumerate(owners):
            assert V >> x & 1
            assert all(weight(V,W,edges) == 0 for W in owners[:x])
        slopes, boundary = [], []
        for V in owners:
            u = weight(V,fixed_zero,edges)
            v = weight(V,fixed_one,edges)
            slopes.append(u-v)
            boundary.append(u+v)
        assert set(slopes) == {h-s} and min(boundary) >= h-a
        if s in (h-1,h):
            f_h = costs[(1 << h)-1]
            assert 2*(f_h-h*(h-a)) == (2*weight(fixed_zero,fixed_one,edges)
                                        + sum(deg-(h-a) for deg in boundary))

        # Walk via a depth-first spanning tree. A round trip visits every
        # assignment and returns to the target. Check every intermediate cut.
        neighbors = {S:[T for T in L if (S^T).bit_count() == 2] for S in L}
        for target in L:
            seen, tour = set(), []
            def visit(S):
                seen.add(S)
                tour.append(S)
                for T in neighbors[S]:
                    if T not in seen:
                        visit(T)
                        tour.append(S)
            visit(target)
            assert seen == set(L) and tour[-1] == target
            C = B[target]
            for X in tour[1:]:
                C = (C & D[X]) | B[X]
                assert C in opts[X]
                stats["steps"] += 1
            prescribed = fixed_one | sum(owners[x] for x in bits(target))
            assert C == prescribed
            stats["targets"] += 1
            stats["intermediate"] += int(C != B[target] and C != D[target])


def networks():
    # Complete n=4 search for r <= 2, binary variable-auxiliary weights,
    # inter-auxiliary weight 0..2, auxiliary anchor biases -4..4. A variable's
    # signed anchor bias is forced by the singleton cost difference. Use its
    # least nonnegative realization. Direct variable edges have weight zero.
    stats = Counter()
    n = 4
    for r in range(3):
        for masks in product(range(16), repeat=r):
            for extra in range(3 if r == 2 else 1):
                inside = [[sum(((S ^ (15 if A >> j & 1 else 0)) & mask).bit_count()
                               for j,mask in enumerate(masks)) + extra*int(A in (1,2))
                           for S in range(16)] for A in range(1 << r)]
                for bias in product(range(-4,5), repeat=r):
                    stats["topologies"] += 1
                    shifts = [sum(bias[j] for j in bits(A)) for A in range(1 << r)]
                    free = [min(i + v for i,v in zip(row,shifts)) for row in zip(*inside)]
                    for a in (0,1):
                        delta = [2-a+free[0]-free[1 << x] for x in range(n)]
                        if not all(2*(val-free[0]+sum(delta[x] for x in bits(S))) ==
                                   S.bit_count()*(4-S.bit_count())+(S.bit_count()+a)%2-a
                                   for S,val in enumerate(free)):
                            continue
                        edges = [(x,n+j,1) for j,mask in enumerate(masks) for x in bits(mask)]
                        if extra:
                            edges.append((4,5,extra))
                        for j,v in enumerate(delta+list(bias)):
                            if v:
                                edges.append((j,n+r+int(v<0),abs(v)))
                        stats["parity",a] += 1
                        check_network(n,r,edges,a,stats)
    print(f"Four-terminal search: {stats['topologies']} choices before solving terminal biases.")
    print(f"Exact profiles found: {stats['parity',0]} even, {stats['parity',1]} odd. "
          f"Of these, {stats['sharp']} attain the unrestricted lower bound.")

    # Explicit sharp example with more auxiliary vertices. Subdivide one unit
    # edge on each of the two four-variable stars, and add a leaf following x2.
    # At a suitable assignment the desired optimum is neither extremal one.
    decorated = [(x,4,1) for x in (1,2,3)]+[(x,5,1) for x in (0,2,3)]
    decorated += [(0,6,1),(6,4,1),(1,7,1),(7,5,1),(2,8,1),(4,10,2),(5,9,2)]
    prev = stats.copy()
    check_network(4,5,decorated,0,stats)
    assert stats["intermediate"] > prev["intermediate"]
    assert stats["sharp"] == prev["sharp"]+1
    print(f"Including a subdivided sharp example: {stats['steps']} walk steps, "
          f"{stats['targets']} targets, {stats['intermediate']} final cuts strictly between the extremal optima.")


def symmetric_profiles():
    total = 0
    for h in range(2,8):
        n = 2*h
        for half in product(range(3),repeat=h):
            if half[-1] and half[-2]:
                continue
            coeff = half+half[-2::-1]
            profile = [sum(w*min(j+max(n-2*i,0), n-j+max(2*i-n,0))
                           for i,w in enumerate(coeff,1)) for j in range(n+1)]
            assert profile == profile[::-1]
            assert [2*profile[j]-profile[j-1]-profile[j+1] for j in range(1,n)] == [2*w for w in coeff]
            assert profile[h] == h*(profile[1]-profile[0])
            # Directed comparison with all costs multiplied by n.
            for j in range(n+1):
                directed = sum(2*w*min((n-i)*j,i*(n-j)) for i,w in enumerate(coeff,1))
                assert directed == n*(profile[j]-profile[0])
            total += 1
    print(f"{total} symmetric profiles, undirected and directed stars, even arities 4..14, weights 0,1,2.")


if __name__ == "__main__":
    closure_test()
    networks()
    symmetric_profiles()
