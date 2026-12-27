"""Small-field checks via the actual signed sum over the sixteen corners."""
from collections import Counter
from fractions import Fraction
from itertools import product, combinations_with_replacement
from math import factorial, prod

def add_table(p,n):
    xs = list(product(range(p),repeat=n))
    idx = {x:i for i,x in enumerate(xs)}
    return [[idx[tuple((a+b)%p for a,b in zip(x,y))] for y in xs] for x in xs]

def at_origin(add, directions):
    corners = [0]
    for h in directions:
        corners.extend([add[x][h] for x in corners])
    coeff = Counter()
    for i,v in enumerate(corners):
        coeff[v] += (-1)**i.bit_count()
    return coeff

def audit(p,n):
    add=add_table(p,n)
    N=len(add)
    special = (p,n) in ((3,2),(5,1))
    forced = tuples = 0
    for directions in combinations_with_replacement(range(N),4):
        count=24//prod(factorial(z) for z in Counter(directions).values())
        tuples += count
        coeff=at_origin(add,directions)
        if all(a%p==0 for a in coeff.values()):
            forced += count
        elif special:
            # In the codimension-one cases the only surviving linear form
            # on truth tables is a nonzero multiple of the full sum.
            assert len(coeff)==N and len({a%p for a in coeff.values()})==1
    assert tuples == N**4
    extra = (N-1)*(24*N-64) if p==3 else 0
    assert forced == N**4 - (N-1)**4 + extra
    q = Fraction(forced,N**4)
    expected = q+(1-q)/p
    print(f'p={p} n={n} forced={forced}/{N**4} q={q} mean={expected}')
    if special:
        # Generate the cubic function space as the span of evaluated monomials.
        xs=list(product(range(p),repeat=n))
        cubics = {(0,)*N}
        for powers in product(range(p),repeat=n):
            if sum(powers)>3: continue
            row = tuple(prod(a**b for a,b in zip(x,powers))%p for x in xs)
            cubics = {tuple((a+c*b)%p for a,b in zip(u,row))
                      for u in cubics for c in range(p)}
        assert len(cubics)==p**(N-1)
        tally=Counter()
        for F in product(range(p),repeat=N):
            assert (F in cubics)==(sum(F)%p==0)
            if F in cubics:
                tally[1] += 1
            else:
                assert ((F[0]-sum(F))%p,)+F[1:] in cubics
                tally[q] += 1
        assert sum(k*v for k,v in tally.items())/p**N==expected
        print(f'  {tally[1]} cubics, {tally[q]} other tables with exact agreement {N-1}/{N}')

def rotations(p,M):
    # Integer offsets modulo M in each residue class mod p.
    candidates=list(product(*(range(j,M,p) for j in range(p))))
    # The optimal p equally weighted directions can be p consecutive vertices.
    consecutive = [v for v in candidates if any(
        set(v)=={(i+a)%M for a in range(p)} for i in range(M))]
    assert len(consecutive)==M
    rows = []
    for x in range(p):
        errors=[]
        for t in range(p):
            r=(x-t)%2 if p==2 else (x-t+1)%3-1
            assert (x-t-r)%p==0
            errors.append(r)
        rows.append(sorted(errors))
    assert all(row==rows[0] for row in rows)
    print(f'p={p} modulus={M} candidates={len(candidates)} consecutive={len(consecutive)} offsets={rows[0]}')

if __name__=='__main__':
    rotations(2,8)
    rotations(3,9)
    for case in ((3,0),(3,1),(3,2),(3,3),(5,1),(5,2),(7,1)):
        audit(*case)
