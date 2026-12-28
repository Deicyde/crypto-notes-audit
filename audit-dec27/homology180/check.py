"""Small finite comparisons for Note 180. Run with python3 -I -B check.py.

The input of each test is a labelled, undirected simple graph. The lattice
tested here is the weighted integral flow lattice of the paper's K_n.
No surface, mapping class, or arbitrary lattice isometry is simulated.
"""
from collections import defaultdict
from itertools import combinations, permutations, product
from math import factorial

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def bits(indices):
    return sum(1 << j for j in indices)


def push(mask, perm):
    """Image of a subset under the map old index -> new index."""
    return bits(p for j, p in enumerate(perm) if mask >> j & 1)


def edge_maps(m, supports, size):
    """All edge permutations preserving the given uniform set system.

    Check membership and nonmembership whenever the last index of a set
    acquires an image. The triangle search uses no adjacency information.
    """
    previous = [tuple(combinations(range(k), size-1)) for k in range(m)]
    out = set()

    def visit(p, unused):
        k = len(p)
        if not unused:
            out.add(p)
            return
        tests = [(bits(links) | 1 << k in supports, bits(p[j] for j in links))
                 for links in previous[k]]
        for b in unused:
            if all(want == (image | 1 << b in supports) for want, image in tests):
                visit(p + (b,), unused - {b})

    visit((), set(range(m)))
    return out


def geometry(n, edges):
    m = len(edges)
    lookup = {e: i for i, e in enumerate(edges)}
    triangles = {bits(lookup[e] for e in combinations(tri, 2))
                 for tri in combinations(range(n), 3)}
    adjacent = {bits((a,b)) for a,b in combinations(range(m),2)
                if set(edges[a]) & set(edges[b])}
    tri_maps = edge_maps(m, triangles, 3)
    adj_maps = edge_maps(m, adjacent, 2)
    induced = {tuple(lookup[tuple(sorted((p[u],p[v])))] for u,v in edges)
               for p in permutations(range(n))}
    assert tri_maps == induced
    assert len(induced) == (factorial(n) if n >= 3 else 1)
    if n == 4:
        stars = {bits(j for j,e in enumerate(edges) if v in e) for v in range(n)}
        opposite = tuple(lookup[tuple(sorted(set(range(n))-set(e)))] for e in edges)
        extra = adj_maps - tri_maps
        assert extra == {tuple(opposite[j] for j in p) for p in induced}
        assert len(extra) == 24 and not stars & triangles
        for p in extra:
            assert {push(t,p) for t in triangles} == stars
            assert {push(s,p) for s in stars} == triangles
        assert tri_maps <= adj_maps and len(adj_maps) == 48
    else:
        assert adj_maps == tri_maps
    return tri_maps, adj_maps


def divergence(n, edges, flow):
    result = [0]*n
    for (a,b),f in zip(edges, flow):
        result[a] += f
        result[b] -= f
    return result


def flows(n, edges):
    """Fundamental cycles for the spanning star at zero and their parity classes."""
    m = len(edges)
    chords = [i for i, (a,b) in enumerate(edges) if a != 0]
    basis = []
    for i in chords:
        a,b = edges[i]
        row = [0]*m
        row[edges.index((0,a))], row[i], row[edges.index((0,b))] = 1,1,-1
        assert not any(divergence(n,edges,row))
        assert all(row[j] == int(i==j) for j in chords)
        basis.append(row)
    rank = len(basis)
    assert rank == m - max(n-1,0)
    # Edge e is the linear functional with this bit mask on chord coordinates.
    linear = [bits(j for j,z in enumerate(basis) if z[e]) for e in range(m)]
    cycles = [bits(e for e,chi in enumerate(linear) if (x & chi).bit_count() % 2)
              for x in range(1 << rank)]
    assert len(set(cycles)) == len(cycles)
    even = {mask for mask in range(1<<m)
            if all(d % 2 == 0 for d in divergence(n, edges, [(mask>>j)&1 for j in range(m)]))}
    assert set(cycles) == even
    if n >= 4:
        assert 0 not in linear and len(set(linear)) == m
    elif n == 3:
        assert linear == [1,1,1]
    elif n == 2:
        assert linear == [0]
    # Independently orient each even subgraph by exhaustive sign search.
    lifts = []
    orientation_count = 0
    for mask in cycles:
        choices = [(-1,1) if mask >> e & 1 else (0,) for e in range(m)]
        balanced = [v for v in product(*choices) if not any(divergence(n,edges,v))]
        assert balanced
        orientation_count += len(balanced)
        v = balanced[0]
        assert all(sum(v[j]*z[e] for j,z in zip(chords,basis)) == v[e]
                   for e in range(m))
        assert bits(e for e,t in enumerate(v) if t) == mask
        lifts.append(v)
    return basis, linear, cycles, lifts, orientation_count


def character_maps(linear, rank):
    """Exhaust all invertible binary maps preserving the coedge characters.

    Chord characters supply the standard basis. Extend their images one
    independent vector at a time. Enforce membership in the designated set
    throughout the subspace just determined, without using the triangles.
    """
    support = set(linear) - {0}
    assert all(1 << j in support for j in range(rank))
    out = set()

    def extend(table):
        offset = len(table)
        if offset == 1 << rank:
            assert len(set(table)) == offset
            out.add(table)
            return
        for c in support - set(table):
            others = tuple(x ^ c for x in table)
            if all((offset+j in support) == (z in support) for j,z in enumerate(others)):
                extend(table + others)

    extend((0,))
    return out


def walsh(values):
    """Unnormalized integer Fourier coefficients indexed by binary characters."""
    a = values.copy()
    h = 1
    while h < len(a):
        for b in range(0, len(a), 2*h):
            for i in range(b,b+h):
                a[i], a[i+h] = a[i]+a[i+h], a[i]-a[i+h]
        h *= 2
    return a


def spectrum(graph, linear, cycles, lifts):
    weights = [1+((graph>>e)&1) for e in range(len(linear))]
    F = [sum(w*z*z for w,z in zip(weights,v)) for v in lifts]
    # Every other lift has each squared coordinate at least its parity.
    assert F == [mask.bit_count()+(mask & graph).bit_count() for mask in cycles]
    m = len(cycles)
    observed = walsh(F)
    expect = [0]*m
    for w,c in zip(weights,linear):
        expect[0] += m*w
        expect[c] -= m*w
    assert [2*x for x in observed] == expect
    if len(weights) >= 6:
        assert [(-2*observed[c])//m for c in linear] == weights
        assert {c for c in range(1,m) if observed[c]} == set(linear)
    elif len(weights) == 3:
        assert F == [0,3+graph.bit_count()]
    else:
        assert F == [0]
    return weights


def determinant(a):
    """Fraction-free elimination on positive definite integer matrices."""
    if not a:
        return 1
    a = [r.copy() for r in a]
    old = 1
    for i in range(len(a)-1):
        pivot = a[i][i]
        assert pivot > 0
        for j in range(i+1,len(a)):
            for k in range(i+1,len(a)):
                a[j][k], rem = divmod(pivot*a[j][k]-a[j][i]*a[i][k], old)
                assert rem == 0
        old = pivot
    assert a[-1][-1] > 0
    return a[-1][-1]


def spanning_trees(n, edges):
    if n < 2:
        return [0]  # Empty-matrix determinant convention only.
    result = []
    for tree in combinations(range(len(edges)),n-1):
        seen = {0}
        for _ in range(n-1):
            for j in tree:
                if seen.intersection(edges[j]):
                    seen.update(edges[j])
        if len(seen) == n:
            result.append(bits(tree))
    assert len(result) == n**(n-2)
    return result


def gram_det(weights, basis):
    gram = [[sum(w*a*b for w,a,b in zip(weights,v,u)) for v in basis] for u in basis]
    return determinant(gram)


def graph_key(n, edges, graph):
    """Ordinary vertex relabelling, independent of the edge-permutation search."""
    E = {edges[i] for i in range(len(edges)) if graph >> i & 1}
    return n, min(bits(i for i,(u,v) in enumerate(edges) if tuple(sorted((p[u],p[v]))) in E)
                  for p in permutations(range(n)))


def matrix_key(n, edges, graph):
    """Lean graphMatrix at one common legal side 5 (Reduction parameter 3).

    Canonicalize independent row and column permutations. For each column
    order, sorting the rows minimizes over all row orders.
    """
    D = [[6]*5 for _ in range(5)]
    for i in range(n):
        D[i][i] = 8
    for i,(u,v) in enumerate(edges):
        if graph >> i & 1:
            D[u][v] = D[v][u] = 7
    assert sum(row.count(8) for row in D) == n
    assert sum(row.count(7) for row in D) == 2*graph.bit_count()
    return min(tuple(sorted(tuple(row[j] for j in p) for row in D))
               for p in permutations(range(5)))


def main():
    by_graph, by_matrix = {}, {}
    labelled = pairs = transforms = 0
    print('Orders 0 and 1 are boundary checks. Paper construction starts at order 2.')
    for n in range(6):
        edges = list(combinations(range(n),2))
        tri, adj = geometry(n,edges)
        B, linear, cycles, lifts, orientations = flows(n,edges)
        maps = character_maps(linear,len(B))
        if n >= 4:
            perm_from_linear = {tuple(linear.index(t[c]) for c in linear) for t in maps}
            assert perm_from_linear == tri and len(maps) == len(tri)
        else:
            assert len(maps) == 1
        trees = spanning_trees(n,edges)
        count = 1 << len(edges)
        ordinary, triangle, adjacent, det = [], [], [], []
        for g in range(count):
            weights = spectrum(g,linear,cycles,lifts)
            transforms += len(cycles)
            d = gram_det(weights,B)
            assert d == sum(1 << (g & ~t).bit_count() for t in trees)
            det.append(d)
            k = graph_key(n,edges,g)
            ordinary.append(k)
            triangle.append(min(push(g,p) for p in tri))
            adjacent.append(min(push(g,p) for p in adj))
            matrix = matrix_key(n,edges,g)
            assert by_graph.setdefault(k,matrix) == matrix
            assert by_matrix.setdefault(matrix,k) == k
        for i in range(count):
            for j in range(count):
                assert (ordinary[i] == ordinary[j]) == (triangle[i] == triangle[j])
        # Compare each determinant on a full ordinary isomorphism class.
        det_by_iso = defaultdict(set)
        for k,d in zip(ordinary,det):
            det_by_iso[k].add(d)
        assert all(len(values)==1 for values in det_by_iso.values())
        assert len(set(ordinary)) == [1,1,2,4,11,34][n]
        print(f'n={n} labelled={count} edge maps (triangle,adjacency)=({len(tri)},{len(adj)}) '
              f'classes (graph,triangle,adjacency)=({len(set(ordinary))},{len(set(triangle))},{len(set(adjacent))}) '
              f'flow rank={len(B)} parity classes={len(cycles)} balanced lifts={orientations} '
              f'binary character maps={len(maps)} '
              f'distinct determinants={len(set(det))}')
        if n == 2:
            assert det == [1,1] and B == []
            print('  Both edge weights have zero flow rank and only the zero parity class.')
        if n == 3:
            assert det == [3 + g.bit_count() for g in range(count)]
            print('  A primitive generator has squared norm 3 + edge count.')
        if n == 4:
            star = bits(edges.index(e) for e in ((0,1),(0,2),(0,3)))
            triangle3 = bits(edges.index(e) for e in ((0,1),(0,2),(1,2)))
            assert adjacent[star] == adjacent[triangle3] and ordinary[star] != ordinary[triangle3]
            assert (det[star],det[triangle3]) == (49,50)
            print('  All 24 extra adjacency maps swap the stars with the triangles. '
                  'Star and triangle determinants 49 and 50.')
        if n == 5:
            g = bits(edges.index(e) for e in ((0,1),(0,2),(0,3),(0,4),(1,2),(1,3)))
            h = bits(edges.index(e) for e in combinations(range(4),2))
            assert det[g] == det[h] == 1728 and ordinary[g] != ordinary[h]
            assert triangle[g] != triangle[h] and g.bit_count() == h.bit_count() == 6
            print('  Same determinant 1728, different orbits: star at 0 plus 12,13 versus '
                  'K4 on 0,1,2,3 plus isolated 4.')
        labelled += count
        pairs += count**2
    assert len(by_graph) == len(by_matrix) == 53
    print(f'Checked {labelled} labelled graphs, {pairs} equal-order ordered graph pairs, '
          f'{transforms} parity minima and as many integer Walsh coefficients.')
    print('Lean matrix comparison at side 5: exactly 53 classes under independent '
          'row and column permutations across all orders 0 through 5.')


if __name__ == '__main__':
    main()
