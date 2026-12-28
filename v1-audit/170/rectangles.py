"""Verify ordinary resolution derivations and count heavy rows under restrictions."""
from itertools import combinations, permutations
from math import comb


def proof(n):
    R, H = range(n+1), range(n)
    def var(i,j):
        return 1 + i*n + j
    def rectangle(I,J):
        return frozenset(var(i,j) for i in I for j in H if j not in J)
    initial = {rectangle([i],[]) for i in R} | {
        frozenset([-var(i,j),-var(k,j)]) for i,k in combinations(R,2) for j in H}
    derived = set(initial)
    def resolve(c,d,x):
        assert c in derived and d in derived
        assert x in c and -x in d
        out = (c - {x}) | (d - {-x})
        assert not any(-i in out for i in out)
        derived.add(out)
        return out
    rectangles = n+1
    for h in range(1,n+1):
        for I in combinations(R,h+1):
            for J in combinations(H,h):
                rectangles += 1
                j = J[0]
                target = rectangle(I,J)
                tails = {}
                for i in I:
                    line = rectangle(set(I)-{i},J[1:])
                    for k in I:
                        if k!=i:
                            line = resolve(line,frozenset([-var(i,j),-var(k,j)]),var(k,j))
                    tails[i] = line
                    assert line <= target | {-var(i,j)}
                line = rectangle(I[:-1],J[1:])
                for i in I[:-1]:
                    line = resolve(line,tails[i],var(i,j))
                assert line <= target
                derived.add(target) # weakening
    assert rectangles == comb(2*n+1,n) and frozenset() in derived
    print(f"n={n} rectangles={rectangles} distinct lines={len(derived)}")
    return derived


def restrictions(n,m,lines):
    r=(n+1)//2
    u=(r+1)//2
    heavy = [line for line in lines if
             sum(any(-v in line for v in row) or len(line & row)>=u for row in
                 [set(range(1+n*i,1+n*(i+1))) for i in range(n+1)])>=u]
    # For each way of matching m-r' designated rows to n-r holes,
    # collect all unremoved clauses via bit masks.
    index={}
    for a,C in enumerate(heavy):
        for x in C:
            index[x]=index.get(x,0)|(1<<a)
    remove = {}
    shrink = {}
    for i in range(m):
        for j in range(n):
            remove[i,j]=0
            shrink[i,j]=set()
            for h in range(n):
                x=1+i*n+h
                remove[i,j] |= index.get(x if h==j else -x,0)
                shrink[i,j].add(x)
            for k in range(n+1):
                x=1+k*n+j
                shrink[i,j].add(x)
                if k!=i:
                    remove[i,j] |= index.get(-x,0)
    cases=0
    for I in combinations(range(m),n-r):
        for J in permutations(range(n),n-r):
            live=(1<<len(heavy))-1
            fixed=set()
            for pair in zip(I,J):
                live &= ~remove[pair]
                fixed.update(shrink[pair])
            while live:
                C=heavy[(live & -live).bit_length()-1]
                busy={}
                for x in C:
                    if abs(x) in fixed:
                        continue
                    i=(abs(x)-1)//n
                    busy[i]=busy.get(i,0)+(u if x<0 else 1)
                if sum(v>=u for v in busy.values())>=u:
                    break
                live &= live-1
            assert live
            cases+=1
    print(f"m={m} n={n} restrictions={cases} surviving busy threshold={u}")

for n in range(1,8):
    lines=proof(n)
    if n in (4,5,6):
        for m in (n+1,2*n):
            restrictions(n,m,lines)
