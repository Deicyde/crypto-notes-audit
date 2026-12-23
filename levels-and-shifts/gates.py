"""Local checks of the prime-limit reduction in Primes.md. Python 3.10+."""
from itertools import product
from tests import echelon

def check_gates():
    # A Boolean gate constrains its three *positions*. Equal wire IDs may
    # occur more than once. Binary selectors must use the same actual bit.
    for scope in [(0,0,0),(0,0,1),(0,1,0),(0,1,1),(0,1,2)]:
        for val in product((0,1),repeat=1+max(scope)):
            selectors = [s for s in range(3) if all(val[v]==(s==j) for j,v in enumerate(scope))]
            assert len(selectors)==int(sum(val[v] for v in scope)==1)
    for u,v,w in product((0,1),repeat=3):
        aux = [c for c in (0,1) if u+v+c==1 and w+c+0==1]
        assert len(aux) == int(u+v==w)
    for s,b in product((0,1),repeat=2):
        aux = [c for c in (0,1) if s+c+0==1 and b+c+0==1]
        assert len(aux) == int(s==b)
    print('Selectors checked for all 5 equality patterns. Addition and equality truth tables verified.')

def check_equations(p):
    count = witnesses = 0
    triples = list(product(range(p),repeat=3))
    for a,b,c,d in product(range(p),repeat=4):
        sat = [t for t in triples if (a*t[0]+b*t[1]+c*t[2]-d)%p==0]
        # Columns X_{j,a}, Y_{e,t}, then a homogenizing column with value 1.
        end = 3*p + len(sat)
        rows = [{**{3*p+i:1 for i in range(len(sat))},end:p-1}]
        for j in range(3):
            rows.append({**{p*j+r:1 for r in range(p)},end:p-1})
            for r in range(p):
                rows.append({**{3*p+i:1 for i,t in enumerate(sat) if t[j]==r},p*j+r:p-1})
        expected = {j*p+r:coef*r%p for j,coef in enumerate((a,b,c)) for r in range(p)}
        expected[end] = -d%p
        expected = {i:v for i,v in expected.items() if v}
        # The decoded field equation must be in the span of these gate equations.
        assert len(echelon(rows,p))==len(echelon([*rows,expected],p))
        for i,t in enumerate(sat):
            ones = {j*p+r for j,r in enumerate(t)} | {3*p+i,end}
            assert all(sum(row.get(col,0) for col in ones)%p==0 for row in rows)
            witnesses += 1
        count += 1
    print(f'p={p}: checked {count} equations, {witnesses} indicator assignments, all decoded equations in row spans.')

if __name__ == '__main__':
    if not __debug__: raise SystemExit('Enable assertions')
    check_gates()
    check_equations(3)
    check_equations(5)
