"""Finite checks for Note 153's rectangle-dag and width quantifiers."""
from collections import defaultdict
from itertools import combinations, product
from math import prod

def bit(x,i):
    return x>>i&1

def gadget(J):
    share=list(product(range(J),range(1<<J)))
    s=len(share)
    table=[[bit(x,j)^bit(y,i) for j,y in share] for i,x in share]
    # Every monochromatic rectangle can be extended to all eligible columns.
    peak=0
    for rows in range(1,1<<s):
        for b in [0,1]:
            nc=sum(all(table[i][j]==b for i in range(s) if bit(rows,i)) for j in range(s))
            peak=max(peak,rows.bit_count()*nc)
    assert peak*4*J*J==s*s
    parts=defaultdict(set)
    for i,x in share:
        for j,y in share:
            parts[i,j,bit(x,j),bit(y,i)].add(((i,x),(j,y)))
    assert len(parts)==4*J*J
    for piece in parts.values():
        assert len(piece)==peak==prod(len(set(p)) for p in zip(*piece))
    print('J',J,'max area',peak,'out of',s*s,'protocol leaves',len(parts))

def tree(m,v):
    # At each level keep one node with the original label.
    labels={}
    fresh=m
    for d in range(m):
        for k in range(1<<d):
            if k and fresh<v:
                fresh+=1
                labels[d,k]=fresh
            else:
                labels[d,k]=d+1
    assert set(labels.values())==set(range(1,v+1))
    def grow(d,k,trail):
        if d==m:
            return [trail]
        x=labels[d,k]
        a=grow(d+1,2*k,trail|{x})
        b=grow(d+1,2*k+1,trail|{-x})
        return a+b
    clauses=grow(0,0,set())
    assert all(len(set(map(abs,c)))==m for c in clauses)
    assert all(any(-x in d for x in c) for c,d in combinations(clauses,2))
    assert sum(2**(v-len(c)) for c in clauses)==2**v
    level=clauses
    while len(level)>1:
        parents=[]
        for a,b in zip(level[::2],level[1::2]):
            assert len(a-b)==len(b-a)==1 and -(a-b).pop() in (b-a)
            parents.append(a&b)
        level=parents
    assert level==[set()]
    size=2*16**m-1
    print('J 2, v',v,'width',m,'clauses',len(clauses),'optimum',size,'excess over 2^v',size-2**v)
    return size-2**v

def narrow(F,w):
    # Exact non-tautological resolution closure, retaining all widths <= w.
    known=set(c for c in F if len(c)<=w)
    by_lit=defaultdict(set)
    queue=list(known)
    while queue:
        c=queue.pop()
        if not c:
            return True
        for x in c:
            for d in by_lit[-x]:
                r=(c|d)-{x,-x}
                if len(r)>w or any(-y in r for y in r) or r in known:
                    continue
                known.add(r)
                queue.append(r)
            by_lit[x].add(c)
    return False

def chain():
    # Odd total parity at the vertices of K4, one bit on each edge.
    edges=list(combinations(range(4),2))
    G=[]
    for u in range(4):
        incident=[i+1 for i,e in enumerate(edges) if u in e]
        for signs in product([1,-1],repeat=3):
            if signs.count(-1)%2 != int(u==0):
                G.append(frozenset(i*s for i,s in zip(incident,signs)))
    assert not narrow(G,3) and narrow(G,4)
    G.sort(key=lambda c: min(c))
    a=min(G[0])
    assert a<0
    totals=0
    for t in range(1,9):
        X=list(range(7,7+t))
        extra=[(G[0]-{a})|{X[0]}]+[frozenset([-x,y]) for x,y in zip(X,X[1:])]+[frozenset([-X[-1],a])]
        F=G[1:]+extra
        def sub(x):
            return x if abs(x)<=6 else a if x>0 else -a
        mapped=[{sub(x) for x in c} for c in extra]
        assert mapped==[G[0]]+[{a,-a}]*t
        assert not narrow(F,3)
        # Resolve the chain to recover the original clause in width three.
        r=extra[0]
        for x,d in zip(X,extra[1:]):
            assert x in r and -x in d
            r=(r|d)-{x,-x}
            assert len(r)<=3
        assert r==G[0]
        singles=set()
        for assignment in range(1<<(6+t)):
            def true(l):
                return bit(assignment,abs(l)-1)==int(l>0)
            def fails(c):
                return not any(map(true,c))
            false=list(filter(fails,F))
            assert false
            if len(false)==1:
                singles.add(false[0])
            found=next(filter(fails,G))
            if found==G[0]:
                lo,hi,depth=0,t+1,0
                while hi-lo>1:
                    j=(lo+hi)//2
                    if true(X[j-1]):
                        lo=j
                    else:
                        hi=j
                    depth+=1
                assert depth<=t.bit_length()
                found=extra[lo]
            assert found in false
            totals+=1
        assert singles==set(F)
    print('K4 and eight extensions, all width 4. Assignments checked',totals)

for J in [1,2]:
    gadget(J)
assert tree(5,20)>0 and tree(5,21)==-1
chain()
