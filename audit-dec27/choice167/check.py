"""Independent finite checks of both row-width arguments. No outside packages."""
from itertools import product, combinations, combinations_with_replacement
from math import prod
from random import Random

assert __debug__
rng = Random(167)

def exact(p, n, rows):
    return [x for x in product(range(p), repeat=n)
            if all(sum(a*t for a,t in zip(v,x)) % p == b for v,b in rows)]

def close(p, n, rows):
    if any(not any(v) and b for v,b in rows):
        return False, {}
    idx = range(n)
    vals = range(p)
    R = {}
    for i,j in product(idx, repeat=2):
        relevant = [(v,b) for v,b in rows if all(k in (i,j) or not v[k] for k in idx)]
        R[i,j] = {(x,y) for x,y in product(vals, repeat=2)
                  if (i!=j or x==y) and all((v[i]*x+(v[j]*y if j!=i else 0)) % p == b
                                            for v,b in relevant)}
    for _ in range((p*n)**2+1):
        new = {(i,j): {(x,y) for x,y in r if all(
            any((x,t) in R[i,k] and (y,t) in R[j,k] for t in vals) for k in idx)}
               for (i,j),r in R.items()}
        if R == new:
            return all(R[i,i] for i in idx), R
        R = new
    raise AssertionError('pruning failed to stabilize')

def compare(p,n,rows):
    solutions = exact(p,n,rows)
    accepts,R = close(p,n,rows)
    assert accepts == bool(solutions)
    for (i,j),pairs in R.items():
        assert pairs == {(x[i],x[j]) for x in solutions}

num=0
for p in [2,3,4]:
    for n in range(4):
        pool = [(v,b) for v in product(range(p), repeat=n) if sum(t!=0 for t in v)<=2 for b in range(p)]
        for length in range(3):
            for rows in combinations_with_replacement(pool,length):
                compare(p,n,rows)
                num+=1
for p in [6,8,12]:
    for _ in range(50):
        rows=[]
        for _ in range(rng.randint(1,7)):
            a,b = rng.sample(range(3),2)
            v=[0,0,0]
            v[a],v[b] = rng.randrange(p),rng.randrange(p)
            rows.append((v,rng.randrange(p)))
        compare(p,3,rows)
        num+=1
cycle=[((2,4,0),0),((0,2,4),0),((2,0,4),2)]
assert all({x[i] for x in exact(6,3,[row])} == set(range(6)) for row in cycle for i in range(3))
compare(6,3,cycle)
assert not close(6,3,cycle)[0]
print('binary systems checked against exhaustive solutions and pair projections',num+1)
print('modulo 6 triangle retains all six individual values per row and has no solution')

def prime_powers(p):
    q=2
    while p>1:
        b=1
        while p%q==0:
            b*=q
            p//=q
        if b>1:
            yield q,b
        q+=1

def majority(q,b,x,y,z):
    value=0
    scale=1
    while scale<b:
        digits=[t//scale%q for t in (x,y,z)]
        value+=scale*(digits[1] if digits[1]==digits[2] else digits[0])
        scale*=q
    return value

triples=0
for p in range(2,25):
    factors=list(prime_powers(p))
    assert prod(b for _,b in factors)==p
    recover={tuple(w%b for _,b in factors):w for w in range(p)}
    ds=[d for d in range(1,p+1) if p%d==0]
    for x,y,z in product(range(p),repeat=3):
        w=recover[tuple(majority(q,b,x,y,z) for q,b in factors)]
        for d in ds:
            a,b,c=x%d,y%d,z%d
            if a in (b,c): assert w%d==a
            if b==c: assert w%d==b
        triples+=1
print('digit majority checked for all divisors through modulus 24, triples',triples)

def up(v,i):
    return tuple(x+(j==i) for j,x in enumerate(v))

def test_grid(p,m):
    V=list(product(range(m+1),repeat=3))
    E=[(v,i) for v in V for i in range(3) if v[i]<m]
    F=[(v,i,j) for v in V for i,j in combinations(range(3),2) if max(v[i],v[j])<m]
    star={v:[e for e in E if v in (e[0],up(*e))] for v in V}
    faces={e:[] for e in E}
    for f in F:
        v,i,j=f
        for e,sign in [((v,i),1),((up(v,i),j),1),((up(v,j),i),-1),((v,j),-1)]:
            faces[e].append((f,sign))
    def draw(items):
        return {i:rng.randrange(p) for i in items}
    def offset(r,a,e):
        return sum(sign*r[f]*a[f] for f,sign in faces[e])%p
    def bd(z,v):
        return sum(z[e]*(1 if up(*e)==v else -1) for e in star[v])%p
    cases=0
    for _ in range(8):
        a,b,phi,r,z,c=draw(F),draw(F),draw(E),draw(F),draw(E),draw(V)
        rp={f:(r[f]+b[f])%p for f in F}
        zp={e:(z[e]+phi[e]+offset(r,a,e))%p for e in E}
        cp={v:(c[v]+bd(phi,v))%p for v in V}
        for v in V:
            fields={f for e in star[v] for f,_ in faces[e]}
            local={f:r[f] for f in fields}
            assert 3<=len(star[v])<=6
            rhs=(bd(z,v)-c[v])%p
            assert (bd(zp,v)-cp[v])%p==rhs
            for e in star[v]:
                assert all((local[f]+b[f])%p==rp[f] for f,_ in faces[e])
                assert (z[e]+phi[e]+offset(local,a,e))%p==zp[e]
            # Signed old contributions and the forced private prefix variables.
            terms=[rng.randrange(p) for e in star[v]]
            prefix=[sum(terms[:i])%p for i in range(2,len(terms)-1)]
            left=[terms[0]]+prefix
            right=terms[1:-1]
            last=[-w for w in prefix]+[terms[-1]]
            assert len(left)==len(right)==len(last)==len(terms)-2
            outputs=[(x+y+w)%p for x,y,w in zip(left,right,last)]
            assert outputs==[0]*len(prefix)+[sum(terms)%p]
            cases+=1
    return cases
print('local grid actions, right-hand sides and split rows checked',
      sum(test_grid(p,m) for p in (2,3,4,6) for m in (1,2,3)))
