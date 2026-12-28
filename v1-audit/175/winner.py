"""Check the actual first-form and first-premise searches of Note 175.
Represent a clause by the conjunction defining its false set.  A row is
2*mask + rhs.  Variable numbers are the bit positions of mask."""
from functools import lru_cache
from itertools import product

def eq(mask, rhs):
    return 2*mask + rhs

def red(rows, e):
    for row in rows:
        if row == 1:
            return 0  # Inconsistent assumptions imply everything
        if e & (1 << (row.bit_length()-1)):
            e ^= row
    return e

def basis(rows):
    out = []
    for e in rows:
        r = red(out, e)
        if r == 1:
            return [1]
        if r:
            out.append(r)
    return out

def implies(rows, goal):
    return all(not red(rows, e) for e in goal)

def family(n):
    x,u,v,t = (1<<i for i in range(4))
    y,z,a,b = ([1<<(4+4*i+j) for i in range(n)] for j in range(4))
    forms, owner, expect = {}, {}, {}
    def add(key,rows,terminal=None,step=None):
        assert key not in forms and (terminal is None) != (step is None)
        forms[key] = tuple(rows)
        if terminal is not None:
            owner[key] = terminal
        else:
            expect[key] = step
    X = [eq(x,0)]
    U = X + [eq(u,1)]
    e = X + [eq(u,0)]
    add('root', [], step=(x,'X','Bx'))
    add('X', X, step=(u,('E',0),'U'))
    add('Bx',[eq(x,1)],1)
    add('U', U,step=(v,('U',0),('U',1)))
    for c in range(2):
        add(('U',c),U+[eq(v,c)],0)
    for i in range(n):
        add(('E',i),e,step=(z[i],('C',i,0),('C',i,1)))
        for p in range(2):
            branches = [('F',i,p),('F',i,p)]
            branches[p] = ('E',i+1)
            add(('C',i,p),e+[eq(z[i],p)],step=(y[i],*branches))
        for p in range(2):
            add(('F',i,p),e+[eq(z[i],p),eq(y[i],1-p)],
                step=((a,b)[p][i],('A',i,p,0),('A',i,p,1)))
        e = e+[eq(y[i]^z[i],0)]
    add(('E',n),e,step=(t,('T',0),'Bt'))
    for i,p,c in product(range(n),range(2),range(2)):
        add(('A',i,p,c),X+[eq(y[i],1-p),eq((a,b)[p][i],c)],0)
    add('Bt',[eq(u,0),eq(t,1)],1)
    tail = [eq(u,0),eq(t,0)]
    for i in range(n):
        add(('T',i),tail,step=(z[i],('B',i),('T',i+1)))
        add(('B',i),tail+[eq(z[i],0)],1)
        tail = tail+[eq(z[i],1)]
    add(('T',n),tail,1)
    assert len(forms)==11*n+9 and len(set(forms.values()))==len(forms)
    used = [set(),set()]
    for k,side in owner.items():
        for r in forms[k]:
            assert (r//2).bit_count()==1  # ordinary CNF
            used[side].add(r//2)
    assert used[0] & used[1]=={x,u}
    assert used[0] | used[1]=={1<<j for j in range(4+4*n)}
    return forms,owner,expect,sum(used[0])

def search(n,F,O,expected):
    keys = list(F)
    qs = list(dict.fromkeys([0]+[r//2 for rows in F.values() for r in rows]))
    # Check also by enumeration over all full assignments at small n.
    if n<=2:
        full = (1<<(1<<(4+4*n)))-1
        @lru_cache(None)
        def support(r):
            return sum(1<<p for p in range(1<<(4+4*n))
                       if ((p & (r//2)).bit_count()&1)==r%2)
        def sats(rows):
            m=full
            for r in rows:
                m &= support(r)
            return m
        masks = {k:sats(rows) for k,rows in F.items()}
    actual = {}
    for i,k in enumerate(keys):
        if k in O:
            continue
        for h in qs:
            dest = []
            for bit in range(2):
                rows = F[k]+(eq(h,bit),)
                lin = basis(rows)
                j = next((l for l in keys[i+1:] if implies(lin,F[l])),None)
                if n<=2:
                    m = sats(rows)
                    assert j == next((l for l in keys[i+1:] if not (m & ~masks[l])),None)
                if j is None:
                    break
                dest.append(j)
            if len(dest)==2:
                actual[k]=(h,*dest)
                break
        assert actual[k]==expected[k],(k,actual[k],expected[k])
    return actual

def play(n,F,O,steps,alice,xu):
    root = ('root',(),None)
    children,win = {},{}
    def visit(p):
        if p in win:
            return win[p]
        k,w,ans = p
        if k in O:
            win[p]=O[k]
            return O[k]
        h,lo,hi=steps[k]
        assert len(F[k])==len(w)
        left = [eq(1<<i,c) for i,c in enumerate(xu)]
        right = left.copy()
        for r,c in zip(F[k],w):
            left.append(eq((r//2)&alice,c))
            right.append(eq((r//2)&~alice,c^(r%2)))
        assert basis(left)!=[1] and basis(right)!=[1]
        succ = []
        for c in range(2):
            if ans is None:
                if basis(left+[eq(h&alice,c)])!=[1]:
                    succ.append((k,w,c))
            elif basis(right+[eq(h&~alice,c)])!=[1]:
                dest=(lo,hi)[ans^c]
                lin=basis(left+[eq(h&alice,ans)])
                vals=tuple(red(lin,eq((r//2)&alice,0)) for r in F[dest])
                assert set(vals)<={0,1}
                succ.append((dest,vals,None))
        assert succ
        children[p]=set(succ)
        wins=[visit(q) for q in succ]
        win[p]=(max if ans is None else min)(wins)
        return win[p]
    visit(root)
    return root,children,win

def verify(n):
    F,O,expected,alice=family(n)
    steps=search(n,F,O,expected)
    root,ch,win=play(n,F,O,steps,alice,(0,0))
    assert win[root]==1
    # Alice's move is unique in every winning strategy at a reached line.
    must={root}
    stack=[root]
    while stack:
        p=stack.pop()
        if p not in ch:
            continue
        good={q for q in ch[p] if win[q]}
        if p[2] is None:
            assert len(good)==1
        else:
            assert good==ch[p]
        stack.extend(good-must)
        must.update(good)
    targets={p for p in must if p[0]==('E',n) and p[2] is None}
    assert {p[1] for p in targets}=={(0,0)+w for w in product(range(2),repeat=n)}
    worst=0
    for target in targets:
        S={root}
        todo=[root]
        while todo:
            p=todo.pop()
            if p==target:
                continue
            if p not in ch:
                assert win[p]==0
                continue
            poss=ch[p]
            if p[2] is not None:  # Bob
                if p[0][0]=='E':
                    bit=target[1][2+p[0][1]]
                    poss={q for q in poss if q[0][2]==bit}
                assert len(poss)==1
            todo.extend(poss-S)
            S.update(poss)
        assert target in S
        worst=max(worst,len(S))
    assert len(must)==8*2**n+3*n
    assert worst==10*n+5<=3*len(F)
    for xu,who in [((0,1),0),((1,0),1),((1,1),1)]:
        v,_,w=play(n,F,O,steps,alice,xu)
        assert w[v]==who
    print(n,len(F),len(win),len(must),len(targets),worst)

print('n lines reached min_Alice forced_endpoints max_modified_Bob')
for n in (1,2,3,4,5,6,8,10):
    verify(n)
n=2**24
s=3*(11*n+9)
d=s.bit_length()+1
bits=((2**d+1)*(d+2)).bit_length()+288*d**3
assert bits<n
print('n',n,'s',s,'d',d,'query_budget_bits',bits)
