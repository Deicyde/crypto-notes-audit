"""Note 211. Exact history probabilities, jet counts and mean bounds."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb


def predicted(q, m):
    a = Q(q**m, q**m + q - 1)
    excess = a * Q(q - 1, q**(4*m + 1))
    return {'S': 1-a, 'R': a*(1-Q(1,q**m)), 'E': excess, 'D': a*Q(1,q**m)-excess}


def marks(a, c, v):
    assert not ((a or c) and any(v))
    return 'S' if a else 'R' if any(v) else 'E' if c else 'D'


def sweep(q, m):
    # Enumerate all q^(4m) unrestricted second polynomials at each evaluation point.
    # Only the first value of the first polynomial is used. A free value is uniform.
    zero = (0,)*m
    vectors = list(product(range(q), repeat=m))
    for i,j in product(range(q), repeat=2):
        hist = Counter()
        for f in product(vectors, repeat=4):
            v = tuple((r+i*s+j*t+i*j*u)%q for r,s,t,u in zip(*f))
            # a = 0. All q^m second starting vectors are allowed.
            for coin in range(q):
                c = coin if f == (zero,)*4 else 0
                hist[marks(0,c,v)] += q**m
        # a nonzero. Only the zero starting vector and the zero polynomial are allowed.
        for a in range(1,q):
            for c in range(q):
                hist[marks(a,c,zero)] += q**(4*m)
        assert {t:Q(n,sum(hist.values())) for t,n in hist.items()} == predicted(q,m)
    return q**(4*m + 2)


def jets(q,m):
    # Multiply in K[e,h]/(e^2,h^2), using the three nonconstant coefficients.
    changes = list(product(range(q),repeat=3))
    tests = 0
    outcomes = 0
    for a,c in product(range(q),repeat=2):
        for v in product(range(q),repeat=m):
            if (a or c) and any(v):
                continue
            kept = 0
            image = set()
            for x,y in product(range(q),product(range(q),repeat=m)):
                image.add(tuple((x*r+c*s)%q for r,s in zip(v,y))+tuple(a*s%q for s in y))
            for (l,r,t),ys in product(changes,product(changes,repeat=m)):
                tests += 1
                if all(not any(z%q for z in
                    (c*u+l*w,c*b+r*w,c*h+t*w+l*b+r*u,a*u,a*b,a*h))
                    for w,(u,b,h) in zip(v,ys)):
                    kept += 1
            tag = marks(a,c,v)
            s = {'S':m,'R':1,'E':m,'D':0}[tag]
            expected = 1 if tag!='D' else Q(1,q**2)+Q(q*q-1,q**(m+2))
            assert len(image) == q**s
            assert Q(kept,q**(3*(1+m-s))) == expected
            outcomes += 1
    return outcomes, tests


def compare(q,m):
    # A mixed derivative is the cross coefficient from multiplying the two
    # linear forms after the prescribed embeddings of the two arguments.
    count = [0,0]
    total = 0
    for xr, xd, ye in product(range(q),repeat=3):
        for yd in product(range(q),repeat=m):
            total += 1
            for mixed in [0,1]:
                u = (xd,mixed*ye)
                v = [(mixed*xr*(i==0),z) for i,z in enumerate(yd)]
                count[mixed] += all((u[0]*b+u[1]*a)%q == 0 for a,b in v)
    natural = Q(1,q)+Q(q-1,q**(m+1))
    mixed = Q(2*q-1,q**3)+Q(q-1,q**(m+1))
    assert [Q(x,total) for x in count] == [natural,mixed]
    return total


def budgets(q,m):
    p = predicted(q,m)
    assert sum(p.values())==1 and all(x>0 for x in p.values())
    zero = Q(1,q)+Q(q-1,q**(m+1))
    mixed = Q(2*q-1,q**3)+Q(q-1,q**(m+1))
    assert mixed**2 < Q(1,q**3) < zero**3
    deform = Q(1,q*q)+Q(q*q-1,q**(m+2))
    assert zero**2 < Q(1,q) < zero
    assert Q(1,q*q) < deform < Q(1,q)
    rho = p['R'] + m*p['S']
    assert 3*m*p['E']+2*p['D'] < rho/8 < Q(1,4)
    assert 3*(rho+m*p['E']) < 4
    assert p['D'] > Q(1,4*q**m) and p['E'] > Q(1,4*q**(4*m))
    return p


def main():
    for q,m in [(2,1),(2,2),(2,3),(3,1),(3,2),(5,1)]:
        print('control',q,m,'polynomial-point pairs',sweep(q,m),
              'outcomes and jet tests',*jets(q,m))
    for q,m in [(2,2),(3,2),(5,2),(2,3)]:
        print('paired complements',q,m,'inputs per choice',compare(q,m))
    for q,m in product([2**18,3**12,2**20,5**10],[2,3,17,32,128]):
        budgets(q,m)
    print('20 full-range probability and mean checks')
    q,m,b = 2**18,17,3
    p = budgets(q,m)
    d,e = p['D'],p['E']
    # An outcome E,D,D in this order and all D outcomes are rational events.
    assert 3*m > 16*b
    assert Q(1,2**1837) < e*d*d < Q(1,2**1836)
    assert Q(1,2**919) < d**3 < Q(1,2**918)
    fail = sum(comb(b,j)*d**j*(1-d)**(b-j) for j in range(2,4))
    assert fail == 3*d*d-2*d**3
    print('q',q,'m',m,'blocks',b,'3s',3*m,'16b',16*b)
    print('ordered EDD between 2^-1837 and 2^-1836')
    print('DDD between 2^-919 and 2^-918')


if __name__ == '__main__':
    main()
