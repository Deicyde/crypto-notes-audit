"""Finite checks for Cores.md. Standard library, no random trial estimates."""
from itertools import combinations, product
from math import comb, factorial
from random import Random
from collections import Counter
from functools import lru_cache


def partitions(n, k=3):
    # A clause is represented by the cube it excludes, as a bitset of points.
    points = 1 << n
    full = (1 << points)-1
    cube = []
    mask = {}
    bypoint = [[] for _ in range(points)]
    for s in combinations(range(n), k):
        supp = sum(1<<i for i in s)
        for b in product([0,1],repeat=k):
            want = sum(y<<i for i,y in zip(s,b))
            x = sum(1<<a for a in range(points) if a & supp == want)
            cube.append(x)
            mask[x] = supp
            for a in range(points):
                if x>>a & 1:
                    bypoint[a].append(x)
    # Fix the clause violated at zero by permuting names. The first support
    # has comb(n,k) possibilities. Enumerate every completion after this.
    tally = Counter()
    @lru_cache(None)
    def direction(x):
        origin = (x & -x).bit_length()-1
        return sum(1<<(a^origin) for a in range(points) if x>>a & 1)
    @lru_cache(None)
    def coordinate(x):
        d = direction(x)
        return d.bit_count() == 1<<sum((d>>(1<<i)) & 1 for i in range(n))
    @lru_cache(None)
    def merge(xs, ordinary):
        if len(xs)==1:
            return xs[0]==full
        z, *others = xs
        # In any successful hierarchy z has a partner of its own size.
        # Pick a smallest pending block so its partner is already present.
        for j,y in enumerate(others):
            if direction(z)!=direction(y):
                continue
            if ordinary and not coordinate(z|y):
                continue
            rest=others[:j]+others[j+1:]+[z|y]
            if merge(tuple(sorted(rest,key=lambda x:(x.bit_count(),x))),ordinary):
                return True
        return False
    def visit(left, used, chosen):
        if left:
            a = (left & -left).bit_length()-1
            for x in bypoint[a]:
                if left & x == x:
                    visit(left^x, used|mask[x], chosen+[x])
            return
        assert len(chosen)==1<<k
        ordinary, parity = (merge(tuple(sorted(chosen)),mode) for mode in [True,False])
        assert not ordinary or parity
        tally[used.bit_count(), "ordinary" if ordinary else "parity" if parity else "neither"] += comb(n,k)
        if used.bit_count()==(1<<k)-1:
            assert ordinary
            supports = [mask[z] for z in chosen]
            def reconstruct(xs, above):
                if len(xs)==1:
                    assert mask[xs[0]]==above
                    return
                common = full
                for z in xs:
                    common &= mask[z]
                x = common & ~above
                assert x.bit_count()==1
                for val in (0,x):
                    half = [z for z in xs if ((z & -z).bit_length()-1) & x == val]
                    assert len(half)*2==len(xs)
                    reconstruct(half, above|x)
            reconstruct(chosen,0)
            unions=[0]
            for s in supports:
                unions += [v|s for v in unions]
            assert all(u.bit_count()>=j.bit_count() for j,u in enumerate(unions[:-1]))
    visit(full^cube[0],mask[cube[0]],[cube[0]])
    if n==(1<<k)-1:
        assert tally[n,'ordinary']==factorial(n)
    print("n", n, "partitions by number of used names", sorted(tally.items()))


for n in range(3,8):
    partitions(n)


def restrictions():
    # Test the deterministic implication at n=m=16, gamma=1/4.
    # Use a reduced cutoff of three rows, inspecting up to six before
    # restriction. Some samples have a planted three-row collision.
    gen = Random(174)
    count = Counter()
    def row():
        return sum(1<<j for j in gen.sample(range(16),3))
    for planted in [False,True]:
        for trial in range(81):
            F = [row() for _ in range(16)]
            if planted:
                F[1:3] = F[:1]*2
            if trial==80:
                # A translate family of 13 triples on 13 names and three
                # extra rows, either a repeated support or three more lines.
                F=[sum(1<<(3+(i+d)%13) for d in (0,1,4)) for i in range(13)]
                F=([7]*3 if planted else [1|8|32,2|16|64,4|32|128])+F
            def unions(indices,size):
                for J in combinations(indices,size):
                    u = 0
                    for i in J:
                        u |= F[i]
                    yield J,u
            if any(4*u.bit_count()<5*j for j in range(4,7)
                   for J,u in unions(range(16),j)):
                count[planted,"larger obstruction"]+=1
                continue
            R,S = max(((J,u) for j in range(4) for J,u in unions(range(16),j)),
                      key=lambda z:5*len(z[0])-4*z[1].bit_count())
            count[planted, "restricted" if R else "unchanged"]+=1
            if planted:
                assert R==(0,1,2)
            for j in range(1,4):
                for J,u in unions(set(range(16))-set(R),j):
                    assert 4*(u & ~S).bit_count()>=5*j
    print("deterministic restriction cases",sorted(count.items()))
    assert count[True,'restricted'] and count[False,'unchanged']


restrictions()
