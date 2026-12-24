"""Exact transfer restrictions on the 64-element surface."""
from collections import defaultdict
from math import comb
from fractions import Fraction

if not __debug__:
    raise RuntimeError("Assertions are required")


def reduce(k):
    return 1+(k-1)%63 if k else 0


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            k = row.bit_length()-1
            if k not in pivots:
                pivots[k] = row
                break
            row ^= pivots[k]
    return len(pivots)


def restrictions():
    blocks = defaultdict(list)
    for a in range(17):
        for b in range(64):
            for k in range(64):
                blocks[(a+8*k)%63,(b+k)%63].append((a,b,k))
    total = [0]*6
    partial = [0]*4
    for block,terms in blocks.items():
        constraints = defaultdict(int)
        moments = defaultdict(int)
        small = defaultdict(int)
        for i,(a,b,k) in enumerate(terms):
            for r in range(k+1):
                y = reduce(b+r)
                if y>16 and comb(k,r)%2:
                    constraints[reduce(a+8*r),y,k-r] ^= 1<<i
            # Fiber moments t^u (t^8+x y^8)^v
            for u in range(4):
                for v in range(4):
                    for e in range(v+1):
                        if comb(v,e)%2 and k+u+8*(v-e)==63:
                            small[u,v,reduce(a+e),reduce(b+8*e)] ^= 1<<i
            if k in (63,62,55,54):
                j = {63:0,62:1,55:2,54:3}[k]
                moments[j,a,b] ^= 1<<i
                if j<2:
                    moments[j+2,reduce(a+1),reduce(b+8)] ^= 1<<i
        equations = list(constraints.values())
        total[0] += len(terms)-rank(equations)
        for j in range(4):
            equations.extend(v for (r,x,y),v in moments.items() if r==j and max(x,y)>(2 if j else 1))
            total[j+1] += len(terms)-rank(equations)
        equations.extend(moments.values())
        total[-1] += len(terms)-rank(equations)
        equations = list(constraints.values())
        for d in range(4):
            equations.extend(z for (u,v,x,y),z in small.items() if max(u,v)==d and x>9+d)
            partial[d]+=len(terms)-rank(equations)
    print("Initial, full transfers cumulatively, all four moments zero:",total)
    print("Partial transfers cumulatively:",partial)
    assert total == [12489,12382,12271,12161,12041,12010]
    assert partial == [12483,12472,12455,12431]
    defect = 63*(total[0]-partial[-1])+(total[0]-total[4])
    bound=Fraction(4096*total[0]-defect,64**3)
    print(f"Defect at least {defect}, upper bound {bound} = {float(bound)}")


def test():
    tests = [([(8,6),(16,2)]+[(8*r,0) for r in range(3,8)],range(10,14)),
             ([(0, 14), (2, 12), (2, 14), (8, 7), (8, 8), (10, 5), (10, 7), (32, 0), (32, 14), (34, 12), (34, 14), (40, 6), (40, 8), (42, 4), (42, 6)], [14]),
             ([(0, 10), (0, 14), (0, 22), (2, 12), (2, 14), (2, 20), (2, 22), (8, 7), (8, 8), (8, 14), (8, 16), (10, 5), (10, 7), (10, 12), (10, 14), (16, 2), (16, 8), (16, 14), (16, 22), (18, 12), (18, 14), (18, 20), (18, 22), (24, 6), (24, 8), (24, 14), (24, 16), (26, 4), (26, 6), (26, 12), (26, 14)], [15]),
             ([(0, 14), (0, 16), (0, 30), (2, 12), (2, 14), (2, 28), (2, 30), (8, 7), (8, 8), (8, 22), (8, 24), (10, 5), (10, 7), (10, 20), (10, 22)], [16]),
             ([(0, 10), (0, 16), (0, 24)], [17]),
             ([(0, 16)], [18]),
             ([(0, 10)], [19]),
             ]
    for terms,shifts in tests:
        assert min((i+2*j)%63 for i,j in terms)>19
        row=set()
        for i,j in terms:
            for a in range(i+1):
                for k in range(j+1):
                    if (comb(i,a)*comb(j,k))%2:
                        row ^= {(a,k)}
        row.remove((0,0))
        for e in shifts:
            assert min((8*(a+k)+e)%63 for a,k in row)>min(e+6,19)
    print("All partial transfer certificates checked.")


test()
restrictions()
