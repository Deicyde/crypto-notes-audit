"""Exact counts for the conditional laws. Only the displayed logarithms are rounded."""
from collections import Counter
from fractions import Fraction as Q
from math import log2, fsum

if not __debug__:
    raise RuntimeError("Enable assertions")

def check(n,modulus):
    N = 1<<n
    G = range(N)
    def mul(a,b):
        r = 0
        while b:
            if b&1:
                r ^= a
            a <<= 1
            if a&N:
                a ^= modulus
            b >>= 1
        return r
    # The residue of X generates every nonzero element, so this is a field.
    powers = set()
    v = 1
    for _ in range(N-1):
        powers.add(v)
        v = mul(v,2)
    assert v==1 and powers==set(range(1,N))
    sq = [mul(a,a) for a in G]
    cube = [mul(sq[a],a) for a in G]
    assert sorted(cube)==list(G)
    tags = [x&~1 for x in cube]
    def P(x):
        return sum((x>>i)&7==7 for i in range(0,n-2,3))&1
    def dot(x,y):
        return (x&y).bit_count()&1
    def row_action(z,y):
        return dot(z,y) ^ (z if y&1 else 0)
    def packed(z):
        return sum(row_action(z,1<<j)<<(n*j) for j in range(n))
    base = [P(x) for x in G]
    B,phi = [],[]
    for a in G:
        g = [base[x^a]^base[x] for x in G]
        q = [g[x]^((x&1)*dot(tags[a],x)) for x in G]
        assert sum((-1)**(q[x]^g[x]) for x in G)==(N if tags[a]==0 else N//2)
        def hessian(table):
            return sum((table[0]^table[1<<i]^table[1<<j]^table[(1<<i)^(1<<j)])<<(n*i+j)
                       for i in range(n) for j in range(n))
        B.append(hessian(g))
        phi.append(hessian(q))
        assert B[a]^phi[a]==packed(tags[a])
        # Check the whole truth table against the recovered quadratic.
        for x in G:
            pairs = sum((phi[a]>>(n*i+j))&1 for i in range(n) if x>>i&1
                        for j in range(i) if x>>j&1)
            linear = sum(q[1<<i]^q[0] for i in range(n) if x>>i&1)
            assert q[x]==(pairs+linear+q[0])%2
    assert all(B[x]^B[y]==B[x^y] for x in G for y in G)
    ker = {z:tuple(y for y in G if row_action(z,y)==0) for z in set(tags)}
    assert len(set(ker.values()))==N//2
    assert all(len(K)==(N if z==0 else N//4) for z,K in ker.items())
    # Fit against the original full domain for each y.
    for y in G:
        mode = max(Counter(row_action(z,y) for z in tags).values())
        assert mode==(N if y==0 else 2 if y&1 else N//2)
    if n==3:
        # Every linear change of slope into the last n-1 coordinates.
        # An affine constant does not change equality of two outputs.
        max_collisions = 0
        from itertools import product
        for cols in product(range(0,N,2),repeat=n):
            table = []
            for a in G:
                value = tags[a]
                for j,col in enumerate(cols):
                    if a>>j&1:
                        value ^= col
                table.append(value)
            collisions = sum(v*v for v in Counter(table).values())
            assert collisions<=N+4*(N-1)
            max_collisions = max(max_collisions,collisions)
        print('linear changes',(N//2)**n,'largest equal-output pair count',max_collisions)
    total_bits = 0
    counts = Counter()
    full = 0
    entropies = []
    for d in G:
        values = []
        for h in G:
            z = (mul(sq[h],d)^mul(sq[d],h))&~1
            matrix = packed(z)
            for c in (G if n<=5 else (0,1,N-1)):
                assert phi[c]^phi[c^d]^phi[c^h]^phi[c^d^h]==matrix
            values.append(z)
        hist = Counter(values)
        # Every fibre of every nonzero difference has size at most four.
        direct = Counter(tags[h]^tags[h^d] for h in G)
        assert d==0 or max(direct.values())<=4
        assert all(direct[x^tags[d]]==k for x,k in hist.items())
        size = hist[0]
        assert set(hist.values())=={size} and size in {2,4,N}
        counts[size] += 1
        total_bits += N*(size.bit_length()-1)
        full += size
        # The (h,y)-atom has mass 1/N² or 4/N². A second kernel is
        # drawn using the posterior weights at this particular y.
        wy = [0]*N
        for z,num in hist.items():
            for y in ker[z]:
                wy[y] += num*(N//len(ker[z]))
        assert sum(wy)==N*N
        if n<=5:
            for y,denom in enumerate(wy):
                weights = [N//len(ker[z]) if y in ker[z] else 0 for z in values]
                assert sum(weights)==denom
                posterior = {z:Q(k*(N//len(ker[z])),denom)
                             for z,k in hist.items() if y in ker[z]}
                assert sum(posterior.values())==1
                for z,prob in posterior.items():
                    joint = [Q(k,N*N)*prob for k in weights]
                    mass = sum(joint)
                    assert mass==Q(hist[z],N*len(ker[z]))
                    assert all(x/mass==Q(k,denom) for x,k in zip(joint,weights))
        Hy = fsum(w*log2(N*N/w) for w in wy)/(N*N)
        entropies.append(n + n-2+2*size/N - Hy)
    assert counts==Counter({N:1,2:N//2,4:N//2-1})
    assert full==4*N-4
    H = Q(total_bits,N*N)
    assert H==Q(3,2)+Q(n-2,N)
    print('n',n,'d by fibre size',sorted(counts.items()),'full kernels',full,'of',N*N)
    print('original bits',H,'resampled bits %.9f'%(fsum(entropies)/N))

for args in [(3,0b1011),(5,0b100101),(7,0b10000011),(9,0b1000010001)]:
    check(*args)
