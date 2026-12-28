"""Exact finite tests of the strict endpoint. Python 3.10+, standard library."""
from itertools import product, combinations_with_replacement
from math import comb


def dot(x,y,q):
    return sum(a*b for a,b in zip(x,y)) % q


def tests(q,h):
    vec = list(product(range(q), repeat=h))
    t = vec[1]
    units = [v for v in vec[1:] if next(i for i in v if i) == 1 and v != t]
    masks = [u for u in vec if dot(u,t,q)==1]
    blocks = [[u for u in masks if dot(x,u,q)==0] for x in units]
    rank = [[sum(dot(y,u,q)!=0 for u in block) for y in units] for block in blocks]
    assert all(len(block)==q**(h-2) for block in blocks)
    good = 0
    for code in range(1,1<<len(units)):
        rows = [i for i in range(len(units)) if code>>i&1]
        R = len(rows)*q**(h-2)
        strict = True
        for i in rows:
            m = sum(units[j][:-1]==units[i][:-1] for j in rows)
            r = sum(rank[j][i] for j in rows)
            assert q*r == (q-1)*R-(q-m)*q**(h-2)
            strict &= q*r < (q-1)*R
        pencils = {units[i][:-1] for i in rows}
        assert strict == all(sum(units[i][:-1]==p for i in rows)<q for p in pencils)
        good += int(strict)
    for a in range(1,q):
        for v in vec:
            y = tuple(i-j for i,j in zip(v,t))
            r = sum(dot(u,y,q) not in range(1,a+1) for u in vec[1:])
            assert r==q**h-1-int(v!=t)*a*q**(h-1)
    print('q,h',q,h,'nonempty sets',code,'strict',good,'translated degrees',q-1)


def circuits():
    assert comb(13,4)==715>2*(10+3+2)**2
    # Evaluate along each of the first five coordinate axes, modulo X^5.
    # The remaining variables and zero all give zero. Subtraction is addition.
    tables = [[0]*32 for _ in range(32)]
    for x,y in product(range(32),repeat=2):
        z = 0
        for j in range(5):
            if x>>j&1:
                z ^= y<<j
        tables[x][y] = z&31
    initial = [(0,)*5,(1,)*5]+[tuple(2*int(i==j) for j in range(5)) for i in range(5)]
    seen = {0}
    def visit(nodes,left):
        if not left:
            return 1
        total = 0
        for x,y in combinations_with_replacement(nodes,2):
            for z in (tuple(i^j for i,j in zip(x,y)),tuple(tables[i][j] for i,j in zip(x,y))):
                seen.add(sum((i>>4)<<j for j,i in enumerate(z)))
                total += visit(nodes+[z],left-1)
        return total
    count = visit(initial,3)
    assert seen == {i for i in range(32) if i.bit_count()<=2}
    def rank(x):
        return x.bit_count()+x.bit_count()%2
    assert max(map(rank,seen))==2 and rank(31)==6 and 3^12^16==31
    print('gate sequences',count,'projected outputs',len(seen),'maximum rank 2, target rank 6')


if __name__=='__main__':
    assert __debug__
    for q,h in [(2,4),(3,2),(3,3),(5,2)]:
        tests(q,h)
    circuits()
