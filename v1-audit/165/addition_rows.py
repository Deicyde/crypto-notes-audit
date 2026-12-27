"""Compile a fixed equation template to a deterministic addition RAM.
The interpreter executes exactly five non-halting instruction forms.
The separate reference writer is allowed to use ordinary Python arithmetic.
"""
from itertools import product
from math import isqrt
if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def layout(template):
    # A function with prefix '!' is private to a copy. Atoms with '?' are unknowns.
    functions, first = {}, {}
    for name, x, y in template:
        functions.setdefault(name, 0)
    for u in [x for _, x, y in template] + [y for _, x, y in template]:
        first.setdefault(u, len(first))
    atoms = [x for _, x, y in template] + [y for _, x, y in template]
    known = [f for f in functions if not f.startswith('!')]
    local = [f for f in functions if f.startswith('!')]
    return known, local, {a:atoms.index(a)+1 for a in first}


def compile_ram(template, B, K):
    """Loops in this compiler unroll fixed constants, independently of the input."""
    shared, local, names = layout(template)
    code = []
    def emit(*ins):
        code.append(ins)
    def copy(a, b):
        emit('add',a,b,'zero')
    def plus(a, b, c):
        emit('add',a,b,c)
    def inc(a):
        plus(a,a,'one')
    def scale(a,b,m):
        assert a != b
        emit('const',a,0)
        for bit in bin(m)[2:]:
            plus(a,a,a)
            if bit == '1':
                plus(a,a,b)
    def unless(a,b,body):
        slot = len(code)
        emit('branch',a,b,None)
        body()
        code[slot] = ('branch',a,b,len(code))
    def on_equal(a,b,body):
        emit('branch',a,b,len(code)+2)
        slot = len(code)
        emit('branch','zero','zero',None)
        body()
        code[slot] = ('branch','zero','zero',len(code))
    def loop(v,limit,body):
        emit('const',v,0)
        slot = len(code)
        def cycle():
            body()
            inc(v)
            emit('branch','zero','zero',slot)
        unless(v,limit,cycle)
    def advance(a,b):
        inc(a)
        on_equal(a,b,lambda: emit('const',a,0))
    def put(a):
        emit('store','ptr',a)
        inc('ptr')

    emit('const','one',1)
    emit('const','two',2)
    scale('Bn','n',B)
    scale('Kn','n',K)
    copy('r','one')
    copy('sq','one')
    def next_square():
        plus('sq','sq','r')
        inc('r')
        plus('sq','sq','r')
    def scan():
        plus('next','i','one')
        on_equal('next','sq',next_square)
    loop('i','Bn',scan)
    plus('b0','r','r')
    plus('b1','b0','one')
    plus('u','sq','r')
    scale('D','u',4)
    inc('D')
    copies = 2*len(template)+2
    scale('S','D',copies)
    scale('base','D',3)
    inc('base')
    scale('N','S',2)
    plus('N','N','base')
    scale('length','N',15)
    for _ in range(6):
        inc('length')
    emit('const','shared',len(shared)+3)
    scale('beta','D',len(local))
    plus('beta','beta','shared')
    plus('idle','beta','D')
    plus('other','idle','one')
    plus('third','other','one')
    plus('reset','third','one')
    plus('cycle','reset','one')
    plus('alphabet','cycle','N')
    plus('k','D','one')
    def save():
        emit('load','word','i')
        plus('addr','length','i')
        emit('store','addr','word')
    loop('i','n',save)
    for a in ('k','N','alphabet','D','one','zero'):
        put(a)

    def row(a,v,b,w,c,z):
        plus('next','q','one')
        on_equal('next','N',lambda: emit('const','next',0))
        plus('letter','cycle','q')
        for letter,target in [(a,v),(b,w),(c,z),('reset','zero'),('letter','next')]:
            put('q')
            put(letter)
            put(target)
        inc('q')

    def idle():
        row('idle','q','other','q','third','q')
    idle()
    loop('i','D',lambda: row('zero','q','one','i','idle','q'))
    for start in ('one','base'):
        copy('first','q')
        def guard():
            plus('col','beta','i')
            plus('dest',start,'i')
            plus('after','i','one')
            plus('succ','q','one')
            on_equal('after','D',lambda: copy('succ','first'))
            on_equal('i','zero',lambda: row('zero','one','two','succ','col','dest'))
            unless('i','zero',lambda: row('two','succ','col','dest','idle','q'))
        loop('i','D',guard)
    loop('i','S',idle)
    for j in range(copies):
        f,x,y = template[j if j < len(template) else 0]
        if f in shared:
            emit('const','fl',3+shared.index(f))
        else:
            scale('fl','D',local.index(f))
            plus('fl','fl','shared')
        for v in ('position','index','low0','high0','sum0','low1','high1','sum1','cap','bit'):
            emit('const',v,0)
        def output(dest,atom):
            if atom.startswith('?'):
                scale(dest,'D',names[atom])
                plus(dest,dest,'i')
            elif atom.startswith('#'):
                emit('const',dest,0)
                for _ in range(int(atom[1:])):
                    advance(dest,'D')
            else:
                copy(dest,atom)
            plus(dest,dest,'base')
        def emit_copy():
            plus('addr','length','position')
            emit('load','input','addr')
            output('arg',x)
            output('val',y)
            row('zero','arg','fl','val','idle','q')
            if f in local:
                inc('fl')
            for a,b in [('position','n'),('index','Kn'),('cap','sq'),('bit','two')]:
                advance(a,b)
            for s in ('0','1'):
                b='b'+s
                advance('sum'+s,b)
                inc('low'+s)
                def carry():
                    emit('const','low'+s,0)
                    inc('high'+s)
                    advance('sum'+s,b)
                on_equal('low'+s,b,carry)
        loop('i','D',emit_copy)
    copy('n','ptr')
    emit('accept')
    return code


def run(code,x):
    from collections import defaultdict
    R = defaultdict(int, n=len(x))
    mem = defaultdict(int,enumerate(x))
    steps = pc = peak = 0
    while True:
        ins = code[pc]
        op = ins[0]
        if op == 'accept':
            break
        pc += 1
        steps += 1
        a,b = ins[1:3]
        if op == 'branch':
            if R[a] == R[b]:
                pc = ins[3]
        elif op == 'const':
            R[a] = b
        elif op == 'add':
            R[a] = R[b]+R[ins[3]]
        elif op == 'load':
            R[a] = mem[R[b]]
        elif op == 'store':
            mem[R[a]] = R[b]
        else:
            raise ValueError(ins)
        peak = max(peak,R[a])
        assert steps <= 500000000
    assert peak >= max(mem.values())
    return [mem[i] for i in range(R['n'])],steps,peak


def automaton(D,eq,F):
    """Independent state table for a list of equations on S names."""
    S = len(eq)
    N = 1 + 3*D + 2*S
    beta,base = 3+F, 3*D+1
    idle = beta+D
    reset = idle+3
    A = reset+1+N
    header = [D+1,N,A,D,1,0]
    rows = []
    for q in range(N):
        t = [(reset,0),(reset+1+q,(q+1)%N)]
        if 1 <= q <= D:
            t += [(0,q),(1,q-1),(idle,q)]
        elif D < q < base:
            bank,i = divmod(q-D-1,D)
            dest = base+i if bank else i+1
            t += [(beta+i,dest),(2,D+1+D*bank+(i+1)%D),(idle,q) if i else (0,1)]
        elif q >= base+S:
            f,u,v = eq[q-base-S]
            t += [(0,base+u),(3+f,base+v),(idle,q)]
        else:
            t += [(idle+j,q) for j in range(3)]
        rows.extend((q,c,d) for c,d in sorted(t))
    assert len({(q,c) for q,c,d in rows}) == len(rows) == 5*N
    assert {c for q,c,d in rows} == set(range(A))
    assert all(0<=q<N and 0<=d<N for q,c,d in rows)
    return header+[a for t in rows for a in t]


def reference(T,B,K,x):
    shared,local,names = layout(T)
    n = len(x)
    r = isqrt(B*n)+1
    D = (2*r+1)**2
    eq = []
    for j in range(2*len(T)+2):
        name,u,v = T[j] if j<len(T) else T[0]
        for i in range(D):
            def val(a):
                if a.startswith('#'):
                    return int(a[1:]) % D
                if a.startswith('?'):
                    return D*names[a]+i
                t = {'i':i,'n':n,'position':i%n,'index':i%(K*n),'input':x[i%n],
                     'cap':i%(r*r),'bit':i%2}
                for odd in (0,1):
                    b = 2*r+odd
                    hi,lo=divmod(i,b)
                    t['high'+str(odd)] = hi
                    t['low'+str(odd)] = lo
                    t['sum'+str(odd)] = (hi+lo)%b
                return t[a]
            f = shared.index(name) if name in shared else len(shared)+local.index(name)*D+i
            eq.append((f,val(u),val(v)))
    return automaton(D,eq,len(shared)+len(local)*D)


if __name__ == '__main__':
    # First template mirrors the source for the constant zero term. The second
    # covers the other known atom types and repeated local functions.
    T = [('memory','position','input')]
    T += [(a,'i',a) for a in ('low0','low1','high0','high1','sum0','sum1','cap','bit')]
    T += [('!imp','#0','#0')]*2
    for B,K,extra in [(2,1,[]),(3,2,[('!h','?x','n'),('!h','index','?x'),('memory','#71','?y')])]:
        template = T+extra
        code = compile_ram(template,B,K)
        print('program',len(code),'instructions, template rows',len(template))
        for n in (2,3,4,5,8,9,12):
            x = [(j*j+1)%n for j in range(n)]
            actual,steps,peak = run(code,x)
            assert actual == reference(template,B,K,x)
            assert max(actual)<len(actual)
            print(f"n={n}, words={len(actual)}, steps={steps}, largest number={peak}")
