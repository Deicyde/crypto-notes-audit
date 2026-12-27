"""Exact primal and dual LP certificates, with no optimization package."""
from itertools import combinations, product
from collections import Counter
from math import lcm
if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def matchings(vertices):
    if not vertices:
        yield ()
        return
    i = vertices[0]
    for j in vertices[1:]:
        for rest in matchings([v for v in vertices if v not in (i,j)]):
            yield ((i,j),) + rest


def check(n):
    edges = list(combinations(range(n),2))
    N, m = len(edges), n//2
    match = [tuple(edges.index(e) for e in M) for M in matchings(list(range(n)))]
    gates = [None]*N
    def fold(op, args):
        u = args[0]
        for v in args[1:]:
            gates.append((op,u,v))
            u = len(gates)-1
        return u
    # A threshold for the number of high prices on every matching.
    output = [fold('and', [fold('or', [fold('and',C) for C in combinations(M,j)])
                            for M in match]) for j in range(1,m+1)]
    scale = lcm(n-1,2)
    mixed_negative = 0
    witnesses = set()
    price_vectors = []
    for bits in product(range(2), repeat=N):
        c = [1+b for b in bits]
        expected = min(sum(c[i] for i in M) for M in match)
        # Primal feasible point t=1, actual Boolean gate values.
        v = list(bits)
        for op,i,j in gates[N:]:
            v.append(min(v[i],v[j]) if op == 'and' else max(v[i],v[j]))
        assert m+sum(v[i] for i in output) == expected
        assert (n-1)*expected <= sum(c)
        price_vectors.append((c,expected))
        if min(bits) == max(bits):
            # Nonnegative multiplier on the barycenter inequality alone.
            x = (scale//(n-1),)*N
        else:
            # Expand the dual identity at every wire and the common scale.
            # Remainder initially -scale*g, then subtract certified slacks.
            rem = [0]*len(gates)
            const = -m*scale
            for i in output:
                rem[i] -= scale
                if v[i]:
                    # Subtract scale*(t - w_i).
                    const -= scale
                    rem[i] += scale
            for i in reversed(range(N,len(gates))):
                if not rem[i]:
                    continue
                a = -rem[i]
                assert a>0 and not v[i]
                op,j,k = gates[i]
                # True gate inequalities: AND <= either input, OR <= sum.
                deps = [j,k] if op == 'or' else [k if v[j] else j]
                rem[i] += a
                for z in deps:
                    assert not v[z]
                    rem[z] -= a
            assert all(h == 0 for h in rem[N:])
            # Add the objective coefficients a_i*(t+w_i).
            x = [-h for h in rem[:N]]
            assert min(x) >= 0
            const += sum(x)
            for i in range(N):
                rem[i] += x[i]
            if const <= 0:
                i = bits.index(0)
                a = -const
                x[i] += a                     # add a*c_i
                const += a
                rem[i] += a
                rem[i] -= a                    # subtract a*w_i
            else:
                i = bits.index(1)
                assert const%2 == 0
                a = const//2
                x[i] -= a                     # subtract a*c_i
                const -= a
                rem[i] -= a
                const -= a                    # subtract a*(t-w_i)
                rem[i] += a
            assert not any(rem) and not const
            x = tuple(x)
            mixed_negative += int(min(x)<0)
        assert sum(a*b for a,b in zip(x,c)) == scale*expected
        witnesses.add(x)

    if n == 4:
        for c,expected in price_vectors:
            assert min(sum(a*b for a,b in zip(x,c)) for x in witnesses) == scale*expected
    print(f"K{n}: {len(gates)-N} gates, {len(price_vectors)} exact primal/dual pairs, "
          f"{mixed_negative} chosen witnesses have a negative coordinate")
    if n==4:
        print("K4: all objectives also checked against every distinct witness")


def triples():
    n=4
    E=list(combinations(range(n),2))
    ms=[tuple(E.index(e) for e in M) for M in matchings(list(range(n)))]
    for a,b,c in [(0,1,2),(1,2,3),(1,2,8),(2,7,9)]:
        h=min(b-a,c-b)
        for W in ms:
            for bits in product((0,1),repeat=len(E)):
                base = [b if i in W else c for i in range(len(E))]
                low = [x-h*y for x,y in zip(base,bits)]
                for i,p in enumerate(low):
                    assert a<=p<=b if i in W else b<=p<=c
                assert sum(low[i] for i in W) == min(sum(low[i] for i in M) for M in ms)
    print("K4: all 768 price-lowering tests passed for four triples")


check(4)
check(6)
triples()
