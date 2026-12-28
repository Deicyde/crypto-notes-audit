"""Independent finite checks using the source tree codec and integer Walsh sums."""
from itertools import product
from collections import Counter

def word(xs):
    return ''.join('1' + ('100' if x else '0') for x in xs) + '0'

def pair(x, y):
    return '1'+word(x)+word(y)

def raw(x,y):
    return sum(a*b*(-1)**(bin(i&j).count('1'))
               for i,a in enumerate(x) for j,b in enumerate(y))

def promised(n, r):
    if r >= 0 and 25*r*r >= 9*n**3:
        return 'YES'
    return 'NO' if 10000*r*r <= n**3 else 'outside'

for k in range(4):
    n = 2**k
    labels = Counter()
    # Walsh transform before dot products, giving one record per complete table.
    vectors = tuple(product((1,-1),repeat=n))
    for y in vectors:
        hy = tuple(sum(b*(-1)**bin(i&j).count('1') for j,b in enumerate(y)) for i in range(n))
        for x in vectors:
            labels[promised(n,sum(a*b for a,b in zip(x,hy)))] += 1
    assert sum(labels.values()) == 2**(2*n) and labels['YES'] > 0
    assert (labels['NO'] > 0) == (k>=2)
    print(f"k={k}: YES={labels['YES']}, NO={labels['NO']}, outside={labels['outside']}")
assert raw((1,1,1,-1),(1,1,1,-1))==8
assert raw((1,1,-1,1),(1,1,1,-1))==0
for k in range(9):
    for x in product((0,1),repeat=k):
        for y in product((0,1),repeat=2):
            assert len(pair(x,y)) == 3+2*(len(x)+len(y)+sum(x)+sum(y))
assert len(pair((),(0,)))==5 and len(pair((),(1,)))==7
print("Pair lengths checked for 2,044 pairs. Empty input plus one witness bit costs 5 or 7.")

def combine(q,bits,p):
    return any(bits) if q=='E' else all(bits) if q=='A' else bool(sum(bits)%p)

def play(qs,p,leaf,limit,padded,path=(),state=None):
    if not qs:
        return leaf[path] if state is None else state
    q = qs[0]
    n = 4 if padded else limit[path]
    def child(i):
        if state is not None:
            bit = state and (q!='M' or i==0)
        else:
            bit = None if i<limit[path] else (q=='A')
        return play(qs[1:],p,leaf,limit,padded,path+(i,),bit)
    return combine(q,[child(i) for i in range(n)],p)

# A binary source tree of height three. Vary the final width with the transcript.
cases = 0
for mode in range(2):
    limit = {():2}
    for i in range(2):
        limit[(i,)]=2
        for j in range(2):
            limit[(i,j)] = 2 if mode==0 or i!=j else 1
    paths = [(i,j,k) for i,j in product(range(2), repeat=2) for k in range(limit[(i,j)])]
    for p,qs in product((2,3),product('EAM',repeat=3)):
        for v in product((False,True),repeat=len(paths)):
            truth = dict(zip(paths,v))
            assert play(qs,p,truth,limit,False)==play(qs,p,truth,limit,True)
            cases += 1
print(f"Compared {cases:,} mixed-quantifier games at primes 2 and 3, including variable widths.")
