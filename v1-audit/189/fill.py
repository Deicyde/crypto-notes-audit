"""Prefix bounds for all words at the fixed two-generator reduction,
two full word instances, and the oriented collar/cap calculations."""
from collections import Counter, defaultdict
from itertools import product, combinations
from dataclasses import dataclass


@dataclass(frozen=True)
class Box:
    # Signed exponent sum and interval over all prefixes for p, then t.
    data: tuple

    def __add__(self, b):
        return Box(tuple((s+t, min(l,s+u), max(h,s+v))
                         for (s,l,h),(t,u,v) in zip(self.data,b.data)))

    def __mul__(self, n):
        a = ZERO
        base = self
        while n:
            if n % 2:
                a = a + base
            base = base + base
            n //= 2
        return a


ZERO = Box(((0,0,0),(0,0,0)))
P = Box(((1,0,1),(0,0,0)))
T = Box(((0,0,0),(1,0,1)))
swap = bytes.maketrans(b"pPtT",b"PpTt")


def inv(a):
    if isinstance(a, Box):
        return Box(tuple((-s,l-s,h-s) for s,l,h in a.data))
    return a[::-1].translate(swap)


def conj(a,b):
    return inv(b) + a + b


def comm(a,b):
    return inv(a) + conj(a,b)


def reduce_word(a):
    stack = bytearray()
    for v in a:
        if stack and stack[-1] == swap[v]:
            stack.pop()
        else:
            stack.append(v)
    return bytes(stack)


def prefix(word):
    bounds = []
    for symbol in (ord('p'),ord('t')):
        s = lo = hi = 0
        for x in word:
            s += (x == symbol) - (x == swap[symbol])
            if s < lo:
                lo = s
            if s > hi:
                hi = s
        bounds.append((s,lo,hi))
    return Box(tuple(bounds))


def build(sample=None):
    # With sample=None take all R of length two and all w.
    # Otherwise use the presentation [empty, empty] and the stated w.
    abstract = sample is None
    p, t, empty = (P,T,ZERO) if abstract else (b'p',b't',b'')
    l = p*2
    a, b = conj(t,l), t
    u, v = 91, 61
    A = [conj(a*u,b*i) for i in range(1,7)]
    B = [conj(b*v,a*i) for i in range(1,7)]
    f = [comm(A[i],B[i]) for i in range(1,6)]
    original = [inv(f[0])+f[i] for i in (1,2)]
    if abstract:
        # Any word in these letters has the same endpoint, so concatenation
        # of all possibilities gives the union of their prefix intervals.
        assert all(x.data[0][0] == x.data[1][0] == 0 for x in original)
        w = sum(original + list(map(inv,original)),ZERO)
        rels = [w,w]
    else:
        w = b''.join(original[i] for i in sample)
        rels = [empty,empty]
    pairs = []
    for i,j in product(range(1,6),repeat=2):
        for y,z,g in product((empty,B[i]),(empty,A[j]),(A[0],B[0],B[0]+A[0])):
            pairs.append((b*(i+1)+y, a*(j+1)+z+g))
    for r in [empty]+rels+[comm(z,f[0]) for z in original]:
        pairs.append((b,a+r))
    assert len(pairs) == 305
    test = comm(comm(w,f[3]),f[4])
    def join(xs):
        return sum(xs,ZERO) if abstract else b''.join(xs)
    six = join([conj(test,(B[0]+A[0])*j) for j in range(6)])
    mid = join([conj(six,a*j) for j in range(u)] +
               [conj(six,b*j) for j in range(1,v)])
    left, right = [], []
    for idx,(g,h) in enumerate(pairs):
        z = comm(conj(a*u,g),conj(b*v,h))
        shift = l*(len(pairs)-idx)
        left.append(conj(conj(z,inv(g)),inv(shift)))
        right.append(conj(conj(z,inv(h)),shift))
    W = join(left+[mid]+right[::-1])
    return (p+W)*3+inv(l)


upper = build()
print("all R,w at k=2 and two relators, second relator bounds:",upper.data)
assert tuple(row[0] for row in upper.data)==(1,0)
short = b'PP'+b't'*182+b'pp'+b'T'*183
assert reduce_word(short)==short and len(short)==369
print("first relator bounds:",prefix(short).data)
for sample in ([],[0]):
    raw = build(sample)
    actual = reduce_word(raw)
    bounds = prefix(actual)
    assert reduce_word(actual)==actual
    for (s,l,h),(t,u,v) in zip(bounds.data,upper.data):
        assert s==t and u<=l<=h<=v
    print("free group input",sample,"raw length",len(raw),"reduced",len(actual),
          "bounds",bounds.data,"triangle count",9*(len(short)+len(actual)))
    del raw, actual


def collar(word):
    circle = {ord("p"):[0,1,2],ord("P"):[0,2,1],ord("t"):[0,3,4],ord("T"):[0,4,3]}
    walk = [x for v in word for x in circle[v]]
    m = len(walk)
    # Distinct vertex names suffice, up to order-preserving renumbering.
    center = 5
    ring = lambda j: 6 + j % m
    faces = []
    for i,x in enumerate(walk):
        y, z, v = ring(i), ring(i+1), walk[(i+1)%m]
        faces.extend([(x,v,y),(y,v,z),(center,y,z)])
    assert len({tuple(sorted(t)) for t in faces})==3*m
    def edges(t):
        a,b,c=t
        return [(a,b),(b,c),(c,a)]
    counts = Counter()
    touches = defaultdict(list)
    for i,face in enumerate(faces):
        for a,b in edges(face):
            key = min(a,b),max(a,b)
            counts[key] += 1 if a<b else -1
            touches[key].append(i)
    assert sum(b>=5 for a,b in touches)==4*m
    assert all(counts[e]==0 and len(v)==2 for e,v in touches.items() if e[1]>=5)
    dual = [set() for _ in faces]
    for (a,b),v in touches.items():
        if b>=5:
            i,j=v
            dual[i].add(j)
            dual[j].add(i)
    reached, stack = {0}, [0]
    while stack:
        more = dual[stack.pop()] - reached
        reached |= more
        stack.extend(more)
    assert len(reached)==len(faces)
    for edge, coordinate in [((1,2),0),((3,4),1)]:
        phi = Counter({edge:1})
        read = lambda a,b: phi[a,b]-phi[b,a]
        h=0
        for i,x in enumerate(walk):
            v,y,z = walk[(i+1)%m],ring(i),ring(i+1)
            d=read(x,v)
            phi[y,v]=phi[y,z]=d
            phi[center,y]=h
            h+=d
        assert h==prefix(word).data[coordinate][0]==counts[edge]
        assert [sum(read(a,b) for a,b in edges(t)) for t in faces] == [0]*(3*m-1)+[h]
    return len(faces)


assert collar(short)==3321
assert collar(b'p')==9
assert collar(b'pptTPptT')==72
print("oriented sectors, incidence, connectivity and two cochains verified on 3 discs")
