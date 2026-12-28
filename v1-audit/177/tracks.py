"""Check the simultaneous safety construction, without assuming a chosen path."""
from itertools import combinations, product
from collections import Counter

def check(w, n, h):
    layers = [[(0, 0)]] + [[(i, j) for j in range(n)] for i in range(1, w+2)]
    vertices = sum(layers, [])
    root = vertices[0]
    last = w+1
    stats = Counter()
    for t in range(h+1):
        for pins in combinations(vertices, t):
            sources = [u for u in pins if u[0] < last]
            for targets in product(*(layers[i+1] for i, _ in sources)):
                if len(set(targets)) < len(targets):
                    continue
                forced = dict(zip(sources, targets))
                occupied = set(pins).union(targets)
                reach = {root}
                at = root
                while at in forced:
                    at = forced[at]
                    reach.add(at)
                for values in product(range(3), repeat=t):
                    gaps = dict(zip(pins, values))
                    if any((gaps[u] == 0) != (u in reach) for u in pins):
                        continue
                    if any(gaps[u] == 0 and u[0] == last for u in pins):
                        continue
                    if any(v in gaps and gaps[v] != gaps[u] for u, v in forced.items()):
                        continue
                    stats['states'] += 1
                    starts = [root]+[u for u in pins if u != root and u not in targets]
                    assert len(starts) <= n
                    for cut in range(h+1, w+1):
                        for a, b in product(layers[cut], layers[cut+1]):
                            if a in occupied or b in occupied:
                                continue
                            routes = [{} for _ in range(n)]
                            for i, u in enumerate(starts):
                                routes[i][u[0]] = u
                                while u in forced:
                                    u = forced[u]
                                    routes[i][u[0]] = u
                            assert cut not in routes[0] and cut+1 not in routes[0]
                            routes[0].update({cut:a, cut+1:b})
                            for j in range(1, last+1):
                                available = set(layers[j]) - {r.get(j) for r in routes}
                                for r in routes:
                                    if j not in r:
                                        r[j] = available.pop()
                                assert not available
                            z, arcs = {}, {}
                            for i, r in enumerate(routes):
                                for j, u in r.items():
                                    z[u] = (int(j>cut) if i == 0 else
                                            gaps[starts[i]] if i < len(starts) else 1)
                                    if j < last:
                                        arcs[u] = r[j+1]
                            assert set(z) == set(vertices)
                            assert gaps.items() <= z.items() and forced.items() <= arcs.items()
                            assert len(set(arcs.values())) == len(arcs) == 1+w*n
                            assert z[root] == 0 and all(z[u] > 0 for u in layers[-1])
                            assert set(z.values()) <= {0, 1}.union(values)
                            assert [(u,v) for u,v in arcs.items() if z[u] != z[v]] == [(a,b)]
                            stats['completions'] += 1
    print('w,n,h', w,n,h, 'rooted states',stats['states'], 'all free edge choices',stats['completions'])

def arithmetic(w, h):
    lg = (w-1).bit_length()
    k = 8*w*lg
    n = k+1
    N = 1+(w+1)*n
    L = 320*n*w*w*lg
    denom = h*(w*(2*N+1))**h
    s = N.bit_length()
    H = (2*s*(w*(N*L+1))**h-1).bit_length()
    assert 64*(h+2)*(2*H+s) <= 160*w*lg
    assert denom.bit_length() < k
    budget = h*h//4
    F = ((w-h)*(n-2*h)**2+budget-1)//budget
    print('w,h',w,h,'s,H',s,H,'log2(R*) >=',k-(denom-1).bit_length(),
          'frontier >=',F,'component >=',(F-1)//2)

if __name__ == '__main__':
    check(3,3,2)
    check(4,4,3)
    arithmetic(2**16,24)
