"""Finite tests for the conversion in Cubic.md. No third-party dependencies."""
from collections import Counter
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def ternary(n, moves, variables, equations):
    # Sheet coordinates are in Z/n. The moves specify the images of the
    # generators. Each equation lists field terms as (column, offset),
    # repeating coefficients and allowing even the empty equation.
    rows = []
    original = []
    for g in range(n):
        zero = (g, "z")
        local = []

        def fresh():
            v = (g, "new", len(local))
            local.append(v)
            return v

        stage = [(zero,zero,zero)]
        for delta in moves:
            nxt = ((g+delta) % n, "z")
            stage.append((zero,nxt,nxt))
        for j in range(variables):
            stage.append(((g,"x",j), fresh(), zero))
        for terms in equations:
            row = [((g+t) % n,"x",j) for j,t in terms]
            original.append(row)
            if not row:
                continue
            acc = row[0]
            for x in row[1:]:
                neg, result = fresh(), fresh()
                stage.extend(((acc,x,neg),(neg,zero,result)))
                acc = result
            stage.append((acc,zero,zero))
        rows.extend(((g,i), terms) for i,terms in enumerate(stage))
    assert len(rows) == n*len(stage)
    return rows, original


def ladder(m):
    assert m > 0
    return [(i,(i+1) % (2*m)) for i in range(2*m)] + [(i,i+m) for i in range(m)]


def cubic(rows):
    adjacency = {}
    color = {}

    def row(key, *terms):
        assert len(set(terms)) == len(terms) == 3 and key not in adjacency
        color[key] = 0
        adjacency[key] = set(terms)
        for v in terms:
            assert v not in color or color[v] == 1
            color[v] = 1
            adjacency.setdefault(v,set()).add(key)

    occurrences = {}
    for (g,i), terms in rows:
        for j,v in enumerate(terms):
            # The occurrence order depends only on slot and equation type.
            slots = occurrences.setdefault(v,{})
            assert (i,j) not in slots
            slots[i,j] = g

    ports = {}
    for v, slots in occurrences.items():
        g, *name = v
        copies = [(slots[i,j],i,j,t) for i,j in sorted(slots) for t in range(3)]
        for e,(a,b) in enumerate(ladder(len(slots))):
            port = (g,"port",*name,e)
            ports[copies[e]] = port
            for h in [a,b]:
                row((g,"eq",*name,h,e),port,(g,"a",*name,h),(g,"b",*name,h))

    for (g,i), _ in rows:
        for t in range(3):
            row((g,"row",i,t), *(ports[g,i,j,t] for j in range(3)))
    assert len(adjacency) == 42*len(rows)
    check_structure(adjacency,color)
    return adjacency,color


def check_structure(graph,color):
    assert len(graph) == len(color) == 2*sum(color.values())
    for v, ns in graph.items():
        assert len(ns)==3
        assert all(v in graph[w] and color[v]!=color[w] for w in ns)


def rank(rows, p):
    # Sparse Gaussian elimination, directly on the rows supplied.
    pivots = {}
    for terms in rows:
        row = {x:v % p for x,v in Counter(terms).items() if v % p}
        while row:
            a = min(row)
            if a not in pivots:
                scale = pow(row[a],-1,p)
                pivots[a] = {x:y*scale % p for x,y in row.items()}
                break
            scale = row[a]
            for x,b in pivots[a].items():
                y = (row.get(x,0)-scale*b) % p
                if y:
                    row[x] = y
                else:
                    row.pop(x,None)
    return len(pivots)


def test_case(n,moves,variables,equations,primes):
    rows,original = ternary(n,moves,variables,equations)
    graph,color = cubic(rows)
    e = len(rows)
    trivariate_count = len({v for _,terms in rows for v in terms})
    result=[]
    for p in primes:
        k = n*variables-rank(original,p)
        k3 = trivariate_count-rank([v for _,v in rows],p)
        assert k3 == k+int(p==3)
        # Direct full adjacency rank, not a substitution of the formula.
        r = rank(graph.values(),p)
        assert r == 2*(21*e-6*e-k3)
        result.append((p,k,r))
    print(f"sheets={n}, moves={moves}, E={e//n}, order={len(graph)}, (p, kernel, rank)={result}")


if __name__ == "__main__":
    for m in range(1,10):
        edges = ladder(m)
        # All vertex subsets would be expensive. Exhaust pairs of edge cuts.
        for i,j in product(range(len(edges)), repeat=2):
            seen={0}
            for _ in range(2*m):
                for a,(x,y) in enumerate(edges):
                    if a not in (i,j) and (x in seen or y in seen):
                        seen.update((x,y))
            assert len(seen)==2*m
    print("All single and double edge cuts tested for the nine smallest occurrence multigraphs.")
    for step in [1,2]:
        test_case(4,[1,step],1,[[(0,0),(0,step)]],[2,3,5,7,11])
    test_case(1,[0],1,[[],[(0,0)]],[2,3,5])
    test_case(2,[1],3,[[(0,0)]*2+[(1,1)]*3,[(0,1),(0,0)],[]],[2,3,5,7])
    # An extra p-fold constraint leaves the source active only modulo p.
    for target in (2,3,5):
        print(f"Additional {target}-fold constraint")
        for step in [1,2]:
            terms = [[(0,0),(0,step)],[(0,0)]*target]
            test_case(4,[1,step],1,terms,[2,3,5,7,11])
