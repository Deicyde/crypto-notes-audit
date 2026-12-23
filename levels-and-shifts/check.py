"""Independent small cases for Note 181. Python 3.10+, standard library only."""
from functools import lru_cache
from itertools import product, permutations
from math import factorial

def window_checks():
    totals = [0, 0, 0]
    for n in range(3):
        # Include one extra symbol in the forbidden words on purpose.
        words = [u for k in range(3) for u in product(range(n+1), repeat=k)]
        for size in range(3):
            for forbidden in product(words, repeat=size):
                w = sum(map(len, forbidden))
                nodes = list(product(range(n), repeat=w+1))
                graph = {u: [v for v in nodes if u[1:] == v[:-1]]
                         if not any(u[:len(t)] == t for t in forbidden) else []
                         for u in nodes}
                totals[0] += 1
                for d in range(1, 7):
                    # Direct periodic sequences, with a distinguished time zero.
                    direct = {a for a in product(range(n), repeat=d)
                              if not any(all(a[(i+j) % d] == letter
                                             for j, letter in enumerate(t))
                                         for i in range(d) for t in forbidden)}
                    # Independent enumeration of all based closed walks.
                    walks = [(u,) for u in nodes]
                    for _ in range(d-1):
                        walks = [p+(v,) for p in walks for v in graph[p[-1]]]
                    closed = [p for p in walks if p[0] in graph[p[-1]]]
                    decoded = [tuple(u[0] for u in p) for p in closed]
                    assert len(closed) == len(direct) and set(decoded) == direct
                    for p, a in zip(closed, decoded):
                        assert all(u == tuple(a[(i+j) % d] for j in range(w+1))
                                   for i, u in enumerate(p))
                    totals[1] += 1
                    totals[2] += len(closed)
    print("words: %d presentations, %d periods tested, %d based closed walks" % tuple(totals))

def mm(x, y):
    return tuple(tuple(sum(a*b for a,b in zip(r,c)) for c in zip(*y)) for r in x)

@lru_cache(None)
def power(a, k):
    if k == 0:
        return tuple(tuple(int(i == j) for j in range(len(a))) for i in range(len(a)))
    return mm(a, power(a, k-1))

def filtered(r, s):
    for x, y in ((r,s),(s,r)):
        z = mm(x,y)
        for i,j,k in product(range(len(r)), repeat=3):
            if (x[i][j] and y[j][k] or z[i][j] and z[j][k]) and not z[i][k]:
                return False
    return True

def same_span(x, y):
    # Rational row spaces in dimension 2. A nonzero minor is a full rank witness.
    def rank(rows):
        if any(a*d != b*c for (a,b),(c,d) in product(rows, repeat=2)):
            return 2
        return int(any(a or b for a,b in rows))
    return rank(x) == rank(y) == rank(x+y)

@lru_cache(None)
def pieces(a):
    # A^2 in dimension two. Each vertex on a cycle already has a loop.
    u = power(a,2)
    reach = tuple(frozenset(j for j in range(2) if i == j or u[i][j]) for i in range(2))
    return tuple(dict.fromkeys(reach[i] for i in range(2) if u[i][i]))

@lru_cache(None)
def filtered_module(a,b,r,k):
    # Embed V_B faithfully with B^(2+k), killing the eventual kernel.
    # Then the row image of A^(-k) R is represented by R B^2.
    image, target = mm(r, power(b,2)), power(b,2+k)
    x, y = pieces(a), pieces(b)
    if len(x) != len(y):
        return False
    for perm in permutations(y):
        if (all((x[i] <= x[j]) == (perm[i] <= perm[j])
                for i,j in product(range(len(x)), repeat=2)) and
            all(same_span([image[i] for i in src], [target[j] for j in dst])
                for src, dst in zip(x,perm))):
            return True
    return False

def representative_checks():
    def matrices(entries):
        return [(a[:2], a[2:]) for a in product(entries, repeat=4)]
    count = yes = no = excluded = 0
    signs = matrices((-1,0,1))
    for a,b in product(matrices((0,1)), repeat=2):
        rs = [r for r in signs if mm(a,r) == mm(r,b)]
        ss = [s for s in signs if mm(b,s) == mm(s,a)]
        for r,s in product(rs,ss):
            rs_prod, sr_prod = mm(r,s), mm(s,r)
            for lag in range(1,4):
                if rs_prod != power(a,lag) or sr_prod != power(b,lag):
                    continue
                for k in (0,1):
                    count += 1
                    good = filtered_module(a,b,r,k)
                    yes += int(good)
                    no += int(not good)
                    excluded += int(good and not filtered(r,s))
                    # N = p = 2. Pad both halves and align the powers.
                    d, e = (-k)%2, (k-lag)%2
                    t, u = mm(power(a,4+d),r), mm(power(b,4+e),s)
                    assert mm(t,u) == power(a,lag+8+d+e)
                    assert mm(u,t) == power(b,lag+8+d+e)
                    assert filtered(t,u) == good, (a,b,r,s,lag,k)
    assert count == yes + no and min(yes,no,excluded) > 0
    print("signed: %d tuples, %d module-filtered, %d not, %d module-filtered rejected before delay"
          % (count,yes,no,excluded))
    print("signed: 0 disagreements after aligned delays")


def small_essential():
    counts = []
    for n in range(1,4):
        graphs = reps = 0
        for cells in product((0,1), repeat=n*n):
            a = tuple(cells[i*n:(i+1)*n] for i in range(n))
            if not all(map(any,a)) or not all(map(any,zip(*a))):
                continue
            graphs += 1
            u, s = power(a,factorial(n)), power(a,2*n*factorial(n))
            reach = {(i,j) for i in range(n) for j in range(n)
                     if any(power(u,t)[i][j] for t in range(n))}
            kernel = [v for v in product((-1,0,1), repeat=n)
                      if not any(mm((v,),power(a,n))[0])]
            for d in product(kernel,repeat=n):
                if mm(a,d) != mm(d,a):
                    continue
                r = tuple(tuple(x+int(i==j) for j,x in enumerate(row))
                          for i,row in enumerate(d))
                assert all((i,j) in reach for i,row in enumerate(r)
                           for j,x in enumerate(row) if x)
                assert mm(r,s) == s == mm(s,r) and filtered(r,s)
                reps += 1
        counts.append((n,graphs,reps))
    print("essential (dimension, binary graphs, bounded identity representatives):",counts)

def concrete_checks():
    a = ((1,0),(0,1))
    b = ((1,1),(0,1))
    c = ((1,1,0),(0,0,1),(0,0,1))
    r,s = ((1,0),(0,1),(0,1)), ((1,1,0),(0,0,1))
    assert mm(r,s) == c and mm(s,r) == b
    for k in range(1,25):
        assert power(b,k) == ((1,k),(0,1))
        assert all(sum(row[i] for i,row in enumerate(power(g,k))) == 2 for g in (a,b,c))
    print("connectors: C = RS, B = SR, all three fixed-point counts = 2 through power 24")
    g = ((1,1,0,0),(1,1,0,0),(0,0,1,1),(0,0,1,1))
    i = power(g,0)
    for c in (-7,-1,1,7):
        x = ((1,0,c,-c),(0,1,-c,c),(0,0,1,0),(0,0,0,1))
        assert mm(g,x) == mm(x,g) == g
        for lag in range(1,25):
            y = power(g,lag)
            assert mm(x,y) == mm(y,x) == y
            assert not filtered(x,y) and filtered(i,y)
    print("identity example: four nonzero coefficients, all lags from 1 to 24 checked")

if __name__ == "__main__":
    window_checks()
    representative_checks()
    concrete_checks()
    small_essential()
