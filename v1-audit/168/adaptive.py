"""Replay the adaptive transcript test with the pinned paper evaluator."""
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from sys import argv

assert __debug__
src = Path(argv[1]) / 'notes/000168-unique-sink-query-lower-bound/code/cube.py'
assert sha256(src.read_bytes()).hexdigest() == 'c9b71c9996386065af49f87c35fb6db81271a03e836112328420de15f6e85285'
spec = spec_from_file_location('cube', src)
cube = module_from_spec(spec)
spec.loader.exec_module(cube)

class Trace(cube.Run):
    def write(self, y):
        super().write(y)
        # Record the Lean test for a completed write, without changing control.
        self.extra = int(sum(self.vertex[i] != bit for i,bit in y.items()) >= self.h)

def ones(bits):
    return {i for i,x in enumerate(bits) if x}

def example(L, k, h):
    m = k*16*h
    assert m % (4*h*16**L) == 0
    for seed in range(20000):
        parent = cube.Instance(L, m, h, seed)
        node = parent
        while node.level > 1:
            node = node.phase(()).decoy
        top = node.phase(())
        Y, B = ones(top.string), ones(top.decoy.string)
        if all(len(set(g)&Y&B) >= h and len((set(g)&Y)-B) >= h and
               len(set(g)-Y) >= 4*h for g in top.blocks):
            return parent,node,top,seed
    raise RuntimeError('no example')

def run(I):
    # The query rule uses only history and target. The extra bits are scored later.
    m,h,L = I.dimension,I.h,I.level
    k = m//(16*h)
    j = 3*k//4
    pre = '00'*sum(m//(h*16**ell) for ell in range(2,L+1))
    log, extra = [], {}
    def ask(v):
        addr = tuple(int(i in v) for i in range(m))
        r = Trace(I,addr)
        assert r.history.startswith(pre)
        text = r.history[len(pre):]
        assert len(text) >= 2
        log.append((bytes(addr),text,bytes(r.target)))
        for z in range(1,k+1):
            bits = text[2*z-2:2*z]
            assert bits in ('00','01')
            if bits == '01':
                return z,ones(r.target),r.extra
        return None,ones(r.target),r.extra
    _, B, _ = ask(set())
    _, Y, _ = ask(B)
    D = Y-B
    protected = {}
    for x in sorted(D):
        light,target,_ = ask(Y^(D-{x}))
        if light is None:
            D.remove(x)
        else:
            protected[x] = light
            if light == j:
                prefix = target
    assert set(protected) == D
    assert all(list(protected.values()).count(a)==h for a in range(1,k+1))
    base = (prefix-{x for x in D if protected[x]<j}) | set(sorted(Y-prefix)[:h-1])
    for x in sorted(set(range(m))-Y):
        light,target,bit = ask(base|{x})
        assert light==j and target==prefix
        extra[x] = bit
    assert len(log) <= m+2
    return log,extra

def verify(L,k,h,dim):
    I,node,top,seed = example(L,k,h)
    j = 3*k//4
    # Slot numbers are internal to the checker. The query rule never gets them.
    pairs = []
    for a in range(k//2,j):
        b = a+k//4
        pool = lambda c: [(c,r) for r,x in enumerate(top.blocks[c]) if not top.string[x]][:4*h]
        pairs.extend(zip(pool(a),pool(b)))
    assert len(pairs) == I.dimension//16
    def at(z):
        return top.blocks[z[0]][z[1]]
    original = [(at(z),at(w)) for z,w in pairs]
    def swap(z,w):
        top.blocks[z[0]][z[1]],top.blocks[w[0]][w[1]] = at(w),at(z)
    ref = None
    patterns = set()
    trials = range(1<<dim) if dim <= 8 else (0,(1<<dim)-1)
    for mask in trials:
        for t,(z,w) in enumerate(pairs[:dim]):
            if mask>>t&1:
                swap(z,w)
        log,extra = run(I)
        if ref is None:
            ref = log
        assert log == ref
        tail = set().union(*top.blocks[j:])
        assert all(bit==int(x in tail) for x,bit in extra.items())
        for t,(x,y) in enumerate(original):
            assert extra[x] == (mask>>t&1) and extra[y] != extra[x]
        patterns.add(tuple(extra[x] for x,_ in original))
        for t,(z,w) in enumerate(pairs[:dim]):
            if mask>>t&1:
                swap(z,w)
    assert len(patterns)==len(trials)
    print('level',L,'blocks',k,'h',h,'seed',seed,'m',I.dimension,'queries',len(ref),
          'swappable pairs',len(pairs),'paper transcripts 1, terminal patterns',len(patterns),flush=True)

if __name__ == '__main__':
    verify(1,8,2,6)
    verify(2,64,2,128)
    for N in [32,64,128,256]:
        # n=2^N. Bound h above by 4*(3N+2*(N^2+2))+1 and below via ln 2 > 1/2.
        n = 1<<N
        H = 4*(3*N+2*(N*N+2))+1
        l = ((n//(4*H)).bit_length()-1)//8
        assert l>=1 and 4*H*2**(8*l)<=n
        assert 3*n+(n+2)*(n+N*n) <= 2**(2*N+N.bit_length()+2)
        assert 2*N+N.bit_length()+2 < N*N
        print('log2 n',N,'certified L >=',l,'coupling error below 2^(-'+str(N*N)+')')
