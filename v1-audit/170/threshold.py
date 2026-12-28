"""Integer replay for Threshold.md. Only the formula shape and rule templates
used here are modeled. No source files or third-party libraries are needed."""
from itertools import product, combinations
from math import comb

# (outer connective, depth, size). Every list entry of a wide MOD is a variable.
atom = ("var", 0, 1)
def count(k):
    return ("mod", 1, k+1)

def neg(A):
    return ("not", A[1], A[2]+1)

def binary(tag, A, B):
    return (tag, max(A[1]+(A[0] != tag), B[1]+(B[0] != tag)), A[2]+B[2]+1)

def join(A, B):
    return binary("or", A, B)

def meet(A, B):
    return binary("and", A, B)

def imp(A, B):
    return join(neg(A), B)

def step(k):
    A = count(k+1)
    B = join(meet(count(k), neg(atom)), meet(count(k), atom))
    ans = meet(imp(A, B), imp(B, A))
    assert (A[1], B[1], imp(A,B)[1], imp(B,A)[1], ans[1]) == (1,3,3,4,5)
    return ans

def check_schemes(q):
    # Step axioms uniquely determine all successors from each starting
    # vector. Enumerate all possible starting vectors, even non-one-hot.
    def update(v, x):
        return tuple(int((v[r] and not x) or (v[r-1] and x)) for r in range(q))
    states = list(product(range(2),repeat=q))
    for v in states:
        for x in range(2):
            w = v
            for _ in range(q):
                w = update(w,x)
            assert w == v
            assert all(update(v,x)[(r+x)%q] == v[r] for r in range(q))
            for y in range(2):
                assert update(update(v,x),y) == update(update(v,y),x)
            for w in states:
                if all(a <= b for a,b in zip(v,w)):
                    assert all(a <= b for a,b in zip(update(v,x),update(w,x)))
    for a,b,c in product(range(2),repeat=3):
        assert not ((not a or c) and (not b or c) and (a or b) and not c)
    print("modulus",q,"initial vectors",len(states),"ordered pairs",len(states)**2)

def trace(q,N):
    assert N>q and N%q
    blocks = list(combinations(range(N),q))
    rows = [[i for i,b in enumerate(blocks) if z in b] for z in range(N)]
    L = sum(map(len,rows))
    assert L == q*comb(N,q)
    lines = size = depth = 0
    def add(f, copies=1):
        nonlocal lines,size,depth
        lines += copies
        size += copies*f[2]
        depth = max(depth,f[1])
    add(count(0))
    word = []
    residue = 0
    for z,row in enumerate(rows):
        assert residue == z%q
        clause = atom
        for _ in row[1:]:
            clause = join(clause, atom)
        add(clause)
        for i in row:
            current = residue
            add(imp(atom,count(len(word))))
            for t,j in enumerate(row):
                if i!=j:
                    assert z in blocks[i] and z in blocks[j]
                    add(join(neg(atom),neg(atom)))
                current = (current+(i==j))%q
                add(step(len(word)+t))
                add(imp(atom,count(len(word)+t+1)))
            assert current == (residue+1)%q
        word.extend(row)
        residue = (residue+1)%q
        for r in range(2,len(row)+1):
            add(imp(("or",1,2*r-1),count(len(word))))
        add(count(len(word)))
    assert residue == N%q != 0
    # Each adjacent swap uses four complete arrays of step axioms to start
    # the implication, then two arrays at each unchanged suffix position.
    swaps = 0
    for j in range(L):
        while j>0 and word[j]<word[j-1]:
            before = word[:]
            word[j-1],word[j] = word[j],word[j-1]
            assert before[:j-1] == word[:j-1] and before[j+1:] == word[j+1:]
            for t in range(j-1,j+1):
                add(step(t),2*q)
            add(imp(count(j+1),count(j+1)),q)
            for t in range(j+1,L):
                add(step(t),2*q)
                add(imp(count(t+1),count(t+1)),q)
            add(count(L))
            swaps += 1
            j -= 1
    assert word == [i for i in range(len(blocks)) for _ in range(q)]
    add(neg(count(0)))
    for j in range(0,L,q):
        assert len(set(word[j:j+q])) == 1
        for t in range(j,j+q):
            add(step(t),q)
        add(neg(count(j+q)))
    add(("const",0,1))
    assert depth==5
    print(f"q={q} N={N} incidences={L} swaps={swaps} depth={depth} lines={lines} symbols={size}")

for q in (2,3,6):
    check_schemes(q)
    trace(q, {2:5,3:7,6:7}[q])
