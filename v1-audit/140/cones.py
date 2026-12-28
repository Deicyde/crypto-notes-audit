"""Exact determinant inequality test for all nonnegative costs in dimension four."""
from itertools import product, combinations
from math import gcd

def det(r):
    if not r:
        return 1
    return sum((-1)**i * x * det([v[:i]+v[i+1:] for v in r[1:]])
               for i,x in enumerate(r[0]) if x)

def rays(n):
    normals = [x for x in product((-1,0,1),repeat=n) if x > (0,)*n]
    out = set()
    for eq in combinations(normals,n-1):
        a = [(-1)**i*det([r[:i]+r[i+1:] for r in eq]) for i in range(n)]
        if max(a) <= 0:
            a = [-x for x in a]
        if min(a) >= 0 and max(a) > 0:
            out.add(tuple(sorted(x//gcd(*a) for x in a)))
    return sorted(out)

def check(n):
    cube = range(2**n)
    full = len(cube)-1
    families = range(2**len(cube))
    inc = [sum(1<<q for q in cube if s & q == s) for s in cube]
    out = [sum(1<<q for q in cube if not s & q) for s in cube]
    trans = []
    for x in cube:
        perm = [0]
        for i in cube:
            perm += [p | (1<<(x^i)) for p in perm]
        trans.append(perm)
    reps = [A for A in families if all(p[A]>=A for p in trans)]
    directions = rays(n)
    print(n, 'rays up to coordinate permutations',directions)
    print(len(reps),'sets up to translation')
    count = tight = 0
    for ray in directions:
        price = [sum(a for j,a in enumerate(ray) if s>>j&1) for s in cube]
        order = sorted(cube,key=price.__getitem__)
        delta = {}
        for A in range(1,len(families),2):
            possible = len(families)-1
            for s in order:
                if not A>>s&1:
                    possible &= ~inc[s]
                if A>>(s^full)&1:
                    possible &= ~out[s]
                if not possible:
                    break
            assert not possible
            boundary = sum(a for i,a in enumerate(ray) if not A>>(1<<i)&1)
            delta[A] = price[s]-boundary
        for A in reps:
            excess = sum(delta[p[A]] for i,p in enumerate(trans) if A>>i&1)
            assert excess <= 0
            tight += excess == 0
            count += 1
    print(count,'checks;', tight,'tight including empty and full sets')
if __name__ == '__main__':
    check(3)
    check(4)
