"""Integer and truth-table checks for the gate accounting in Note 153. Python 3.10+."""
from itertools import combinations, permutations, product
from math import comb
from functools import reduce
from operator import and_, or_


def dnf(n, k, extra):
    """Build a gate list in topological order. Extra gates stress the simple-graph promise."""
    pairs = list(combinations(range(n), 2))
    gates = [('x', e) for e in pairs]
    number = {e: i for i, e in enumerate(pairs)}
    terms = []
    for vertices in combinations(range(n), k):
        terms.append(len(gates))
        gates.append(('and', tuple(number[e] for e in combinations(vertices, 2))))
    gates.append(('or', tuple(terms)))
    assert len(gates) == comb(n, 2) + comb(n, k) + 1
    if extra:
        output = len(gates)-1
        # Read every diagonal, repeat an ordinary input and use both empty gates.
        gates.extend(('x', (i, i)) for i in range(n))
        gates.extend([('x', pairs[0]), ('and', ()), ('or', ())])
        g = len(gates)
        gates.append(('and', (output, g-2)))
        gates.append(('and', (g-3, g-1)))
        gates.append(('or', tuple(range(output+1, output+n+1)) + (g, g+1)))
    return gates


def reduce_gates(original, graph, live, prune):
    gates = [('x', e) for e in graph]
    pos = {e: i for i, e in enumerate(graph)}
    ref = {}
    for i, (op, data) in enumerate(original):
        if op == 'x':
            if data in live:
                new = ('and', tuple(pos[e] for e in live[data]))
            elif prune:
                continue
            else:
                new = ('or', ())
        else:
            keep = tuple(ref[j] for j in data if j in ref)
            new = ('or', ()) if op == 'and' and len(keep) != len(data) else (op, keep)
        ref[i] = len(gates)
        gates.append(new)
    assert ref[len(original)-1] == len(gates)-1
    return gates


def value(gates, inputs, ones):
    values = []
    for op, data in gates:
        if op == 'x':
            x = inputs[data]
        else:
            assert all(0 <= j < len(values) for j in data)
            x = reduce(and_ if op == 'and' else or_, (values[j] for j in data),
                       ones if op == 'and' else 0)
        values.append(x)
    return values[-1]


def check(n, m, t, j, degree, graph):
    k, l = m+j, m*t
    assert n >= 2*k >= 4 and degree >= 2 and t >= 1
    assert n >= m*degree**t + j
    slots = []
    for group in range(m):
        choices = [[edge for edge in graph if edge[0] == u]
                   for u in range(group*t, (group+1)*t)]
        assert all(len(row) <= degree for row in choices)
        block = [(group, a) for a in product(*choices)]
        slots.extend(block + [None]*(degree**t-len(block)))
    slots.extend((m+i, ()) for i in range(j))
    slots.extend([None]*(n-len(slots)))
    live = {}
    for a, b in combinations(range(n), 2):
        if slots[a] is None or slots[b] is None:
            continue
        i, left = slots[a]
        r, right = slots[b]
        edges = left+right
        if i != r and len({v for u,v in edges}) == len(edges):
            live[a, b] = edges
    forced = comb(n, 2)-len(live)
    same = m*comb(degree**t, 2)
    clash = sum(comb(sum(y == v for x,y in graph), 2) for v in range(l)) if t == 1 else 0
    assert forced >= same+clash >= len(graph)
    # One bit per spanning subgraph. Evaluate matching without going through the clique.
    length = 2**len(graph)
    ones = (1 << length)-1
    masks = {e: sum(1 << x for x in range(length) if x >> i & 1) for i,e in enumerate(graph)}
    expected = 0
    for p in permutations(range(l)):
        expected |= reduce(and_, (masks.get(e, 0) for e in enumerate(p)), ones)
    for extra in [False, True]:
        source = dnf(n, k, extra)
        naive = reduce_gates(source, graph, live, False)
        tight = reduce_gates(source, graph, live, True)
        assert len(naive) == len(graph)+len(source)
        assert len(tight) <= len(naive)-forced <= len(source)
        assert value(naive, masks, ones) == value(tight, masks, ones) == expected
        if not extra:
            assert len(tight) == len(naive)-forced
            result = (len(graph), forced, len(source), len(naive), len(tight), length)
    return result


def main():
    exceptional = []
    checks = 0
    for n in range(4, 401):
        for k in range(2, n//2+1):
            checks += 1
            count = comb(n, 2)+comb(n, k)+1
            assert count+n <= n*n+comb(n, k)
            assert count*k**(2*k) <= n**(2*k)
            if (count+n)*k**(2*k) > n**(2*k):
                exceptional.append((n,k,count+n))
    assert exceptional == [(4,2,17)]
    print('DNF bounds checked', checks, 'full diagonal exceptions', exceptional)
    subgraphs = 0
    edges = list(product(range(3), repeat=2))
    for mask in range(512):
        graph = [e for i, e in enumerate(edges) if mask >> i & 1]
        subgraphs += check(9, 3, 1, 0, 3, graph)[-1]
    assert subgraphs == 3**9
    print('3 x 3 hosts', 512, 'host and subgraph pairs', subgraphs)
    print('n k degree | graph edges, false pairs, original, unpruned, pruned, subgraphs')
    for n,m,t,j,d,g in [
        (4,2,1,0,2,list(product(range(2),repeat=2))),
        (4,1,1,1,3,[(0,0)]),
        (8,2,1,2,3,list(product(range(2),repeat=2))),
        (9,3,1,0,3,edges),
        (18,2,2,0,3,[(i,j) for i in range(4) for j in range(4) if i != j])]:
        print(n,m+j,d,'|',*check(n,m,t,j,d,g))


if __name__ == '__main__':
    main()
