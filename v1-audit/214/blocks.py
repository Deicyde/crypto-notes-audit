"""Compare split witnesses in Note 214, including the two empty-block cases."""
from itertools import combinations, permutations, product
from math import prod

if not __debug__:
    raise RuntimeError("Run without -O")


def tabulate(n):
    ground = tuple(range(n))
    orders = tuple(permutations(ground))
    # The paper chooses sets. Compute both polynomials by expansion in row one.
    def expand(rows, cols, alternating):
        if not rows:
            return 1
        return sum((-1 if alternating and b % 2 else 1) * A[n*rows[0]+j] *
                   expand(rows[1:], cols[:b]+cols[b+1:], alternating)
                   for b, j in enumerate(cols))

    def rest(seq):
        return tuple(i for i in ground if i not in seq)

    def as_sets():
        return {(r,c) for k in range(n+1) for r in combinations(ground,k)
                for c in combinations(ground,k) if expand(r,c,True)
                and expand(rest(r),rest(c),False)}

    # For the ordered blocks, use a direct sum over permutations with signs.
    def terms(r,c,det):
        for p in permutations(range(len(c))):
            s = sum(i > j for i,j in combinations(p,2)) if det else 0
            yield (-1)**s, tuple(n*i+c[b] for i,b in zip(r,p))

    def nonzero(poly):
        return sum(s*prod(A[i] for i in indices) for s,indices in poly) != 0

    blocks = [(tuple(sorted(r[:k])),tuple(sorted(c[:k])),
               tuple(terms(r[:k],c[:k],True)),tuple(terms(r[k:],c[k:],False)))
              for k in range(n+1) for r in orders for c in orders]
    total = premise = cancellation = nonprincipal_only = 0
    for A in product((-1,0,1), repeat=n*n):
        total += 1
        diag = any(all(A[n*i+j] for i,j in enumerate(p)) for p in orders)
        expected = as_sets()
        actual = {(r,c) for r,c,d,p in blocks if nonzero(d) and nonzero(p)}
        assert actual == expected and bool(expected) == diag, (n,A)
        if diag:
            premise += 1
            cancellation += ((),()) not in expected and (ground,ground) not in expected
            if all(r!=c for r,c in expected):
                if not nonprincipal_only:
                    print("First example (row-major, indices start at 0):", A)
                    print("All successful (row, column) choices:", sorted(expected))
                nonprincipal_only += 1
    print(f"n={n}: matrices={total}, premise={premise}, both full polynomials zero={cancellation}, only nonprincipal splits={nonprincipal_only}")
    return total


assert sum(map(tabulate, range(4))) == 19768
# Edge weight negative controls: a single edge and a triangle with a repeated value.
def count(edges, options):
    def valid(y):
        def at(v):
            return sum(w for e,w in zip(edges,y) if v in e)
        return all(at(u)!=at(v) for u,v in edges)
    return sum(valid(y) for y in product(set(options), repeat=len(edges)))


triangle = [(0,1),(1,2),(0,2)]
assert count([(0,1)], [0,1,2]) == count(triangle, [0,0,1]) == 0
assert count(triangle, [0,1,2]) == 6
print("No discrepancies in split witnesses. Graph controls: 0, 0, 6.")
