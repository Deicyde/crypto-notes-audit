"""Exact checks for the first order test. No group is enumerated in the large cases."""
from itertools import combinations
from math import comb, factorial

def example():
    k, t = 8, 2
    points = list(combinations(range(k), t))
    n = len(points)
    rank = {p:i for i,p in enumerate(points)}
    def induced(g):
        return tuple(rank[tuple(sorted(g[i] for i in x))] for x in points)
    gens = [induced([(i+1) % k for i in range(k)]), induced([1,0,*range(2,k)])]
    ids = tuple(range(n))
    group, stack = {ids}, [ids]
    while stack:
        u = stack.pop()
        for g in gens:
            v = tuple(g[i] for i in u)
            if v not in group:
                group.add(v)
                stack.append(v)
    assert len(group) == factorial(k)
    assert {g[0] for g in group} == set(ids)
    # The least invariant equivalence identifying 0 with any other point is universal.
    for j in range(1, n):
        neigh = [set() for _ in ids]
        for g in group:
            a, b = g[0], g[j]
            neigh[a].add(b)
            neigh[b].add(a)
        reached = {0}
        for _ in ids:
            reached = reached.union(*(neigh[i] for i in reached))
        assert reached == set(ids)
    x, y = ids, gens[0]
    answers = [g for g in group if all(y[g[i]] == x[i] for i in ids)]
    assert len(answers) == 1 and answers[0] != ids
    assert len(group) <= (n+2)**(31*(n.bit_length()-1))
    print(f"S8 on pairs: degree {n}, primitive, {len(group)} explicit representatives, {len(answers)} solution")

def family(a):
    t = 1 << a
    k = a*t*t
    n = comb(k,t)
    assert k > 2*t and n >= (k//t)**t
    L = n.bit_length()-1
    assert a*t <= L <= 3*a*t
    # A lower bound on log2(k!) and a strict upper bound on log2(k).
    lo = (k//2)*((k//2).bit_length()-1)
    assert lo*18 >= L*L
    assert k*(k-1).bit_length() <= 3*L*L
    limit = (lo-1)//(L*k.bit_length())
    # For each C <= limit, k^(C*L) < k! <= (n+2)^(31*L).
    assert L*limit*k.bit_length() < lo
    if a <= 7:
        order = factorial(k)
        assert limit*L*k.bit_length() < order.bit_length()-1 < 31*L*L
        assert (1 << lo) <= order
        exact = str(order.bit_length()-1)
    else:
        exact = "-"
    print(a,t,k,L,lo,exact,limit)

if __name__ == "__main__":
    example()
    print("a t k floor_log2(n) lower_log2(k!) floor_log2(k!) excluded_C_through")
    for a in (2,3,4,5,6,7,8,10,12):
        family(a)
