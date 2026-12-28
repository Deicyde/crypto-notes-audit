"""One actual cube. Orient each edge toward increasing coordinate."""
from itertools import product, permutations
from math import factorial


def local(eq):
    # Identify (r,s,z) with 4r+2s+z. Test all permutations, including
    # preservation of each separately named tuple orbit.
    def action(a,b,c,d,e):
        return tuple(4*(r^a)+2*(s^b)+(z^(c&r)^(d&s)^e)
                     for r,s,z in product(range(2),repeat=3))
    H = {action(*params) for params in product(range(2),repeat=5)}
    assert len(H)==32
    listing = tuple(range(8))+(2,6,0,1)*6
    images = {tuple(h[i] for i in listing) for h in H}
    def test(r):
        # It suffices to test increasing tuples of distinct points.
        # Permuting or repeating their entries commutes with the action.
        from itertools import combinations
        return [(xs,{tuple(h[i] for i in xs) for h in H})
                for xs in combinations(range(8),r)]
    tests = [test(i) for i in (2,3,4)]
    # Recover relations from actual rows at corner 0. The first
    # edge there has the first four labels in edge_idx order.
    rows = [[] for _ in range(8)]
    for row,y in eq.items():
        if row[0][0] < 4:
            (e,z),b,c = row
            rows[2*e+z].append((b,c,y))
    # The edge also occurs at corner 1. Keep its neighbors separate
    # by looking at the first neighbor's edge class.
    corner = min(b[0]//4 for rs in rows for b,c,y in rs)
    rows = [[t for t in rs if t[0][0]//4==corner] for rs in rows]
    assert all(len(rs)==8 for rs in rows)
    pairs = [{(i,j) for i,j in product(range(8),repeat=2)
              if {r[k] for r in rows[i]} & {r[k] for r in rows[j]}}
             for k in range(2)]
    def paired(a,b,c,d):
        return (a==b and c==d) or (a==c and b==d) or (a==d and b==c)
    def four(i,j,k,l):
        return any((a[2]^b[2]^c[2]^d[2])==0 and
                   all(paired(a[t],b[t],c[t],d[t]) for t in (0,1))
                   for a,b,c,d in product(rows[i],rows[j],rows[k],rows[l]))
    from itertools import combinations_with_replacement
    for i,j,k,l in combinations_with_replacement(range(8),4):
        assert four(i,j,k,l)==(i^j^k^l==0)
    counts = [0]*3
    for h in permutations(range(8)):
        for i,orbits in enumerate(tests):
            if not all(tuple(h[j] for j in xs) in orbit for xs,orbit in orbits):
                break
            counts[i] += 1
        else:
            assert h in H
        assert (h in H)==(tuple(h[i] for i in listing) in images)
        preserves = (all((h[i],h[j]) in rel for rel in pairs for i,j in rel)
                     and all(h[i^j]==h[i]^h[j]^h[0]
                             for i,j in product(range(8),repeat=2)))
        assert preserves==(h in H)
    assert counts==[64,64,32]
    print("eight points:",factorial(8),"permutations, orbit tests",counts,
          "padded listings",len(images),"recovered relations",len(H))


def nullity(rows,p):
    pivots = {}
    for row in rows:
        while row:
            j = min(row)
            if j not in pivots:
                inv = pow(row[j],-1,p)
                pivots[j] = {k:(inv*x)%p for k,x in row.items()}
                break
            a = row[j]
            for k,x in pivots[j].items():
                y = (row.get(k,0)-a*x)%p
                if y:
                    row[k]=y
                else:
                    row.pop(k,None)
    return 12*p*p-len(pivots)


def cube(p):
    # Enumerate equations independently of the permutation formula.
    # Edge (i,v): i is the changing bit, v is the lower endpoint.
    F = range(p)
    edges = [(i,v) for i in range(3) for v in range(8) if not (v>>i)&1]
    faces = [(i,b) for i in range(3) for b in [0,1]]
    def labels(i,v):
        return [faces.index((j,v>>j&1)) for j in range(3) if j!=i]
    def vertex(v):
        return [edges.index((i,v&~(1<<i))) for i in range(3)]
    def sign(i,v):
        return 1 if (v>>i)&1 else -1
    def edge_idx(i,v,r):
        a,b = [r[j] for j in range(3) if j!=i]
        return p*p*vertex(v)[i]+p*a+b
    def equations():
        for v in range(8):
            for r in product(F,repeat=3):
                yield {edge_idx(i,v,r):sign(i,v) for i in range(3)}
    h = nullity(equations(),p)
    assert h==5+6*(p-1)
    eq = {}
    for v in range(8):
        for r in product(F,repeat=3):
            for z in product(F,repeat=3):
                row = tuple((edge_idx(i,v,r),z[i]) for i in range(3))
                assert row not in eq
                eq[row] = sum(sign(i,v)*z[i] for i in range(3))%p
    assert len(eq)==8*p**6

    # Shift every edge of the bottom square by a signed square of the
    # label of that face. For odd p this is not affine.
    def delta(e):
        (i,v),j = edges[e//(p*p)],e%(p*p)
        return (1-2*(i^(v>>(1-i)&1)))*(j%p)**2 if i!=2 and v<4 else 0
    for row,y in eq.items():
        assert eq[tuple((e,(z+delta(e))%p) for e,z in row)]==y
    assert ((2**2-2*1**2)%p==0)==(p==2)

    # Check the independent label permutations and all binary shifts.
    if p==2:
        local(eq)
        for mask in range(64):
            flip = [sum(((mask>>f)&1)<<(1-k) for k,f in enumerate(labels(i,v)))
                    for i,v in edges]
            for row,y in eq.items():
                assert eq[tuple((e^flip[e//4],z) for e,z in row)]==y
        checks = [sum(1<<i for i in row) for row in equations()]
        # Enumerate all 2^11 maps via a basis of the nullspace.
        piv = {}
        for row in checks:
            while row:
                j = row.bit_length()-1
                if j not in piv:
                    piv[j] = row
                    break
                row ^= piv[j]
        free = sorted(set(range(48))-piv.keys())
        assert len(free)==h
        restrictions = set()
        for vals in product(F,repeat=h):
            mask = sum(v<<j for j,v in zip(free,vals))
            for j in sorted(piv):
                mask |= ((mask&piv[j]).bit_count()%2)<<j
            assert all((mask&row).bit_count()%2==0 for row in checks)
            assert all(((mask>>(4*j))&15).bit_count()%2==0 for j in range(12))
            restrictions.add(mask&15)
        assert len(restrictions)==8
    raw = factorial(p)**6*p**h
    listed = p**(6*2+5)
    print("cube p",p,"equations",len(eq),"shift dimension",h,
          "automorphisms before/after listing",raw,listed)


if __name__=='__main__':
    assert __debug__
    for p in (2,3,5):
        cube(p)
