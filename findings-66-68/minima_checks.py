"""Exact finite tests for Note 155. Uses Python's standard library."""
from itertools import product

if not __debug__:
    raise RuntimeError("Run without Python optimization.")

def signs(n, predicate):
    answers = [bool(predicate(v)) for v in range(1<<n)]
    required = set()
    for v,ok in enumerate(answers):
        if ok:
            for i in range(n):
                if not answers[v^(1<<i)]:
                    required.add((i,(v>>i)&1))
    return sum(answers),required

def equal_words(b):
    count, width = 1<<b, 2*b
    mask = (1<<width)-1
    return count*width, lambda v: len({(v>>(width*j))&mask for j in range(count)}) < count

def storage(b):
    # Words are address, u, v and table, in this order.
    count = 1<<b
    def accept(x):
        def word(j):
            return (x>>(b*j))&(count-1)
        a = word(0)
        return word(1 + 2*count + word(1+a)) == word(1+count+a)
    return b*(1+3*count), accept

for name,fun,largest in [('twoEqualWords',equal_words,2),('storageAccess',storage,1)]:
    for b in range(largest+1):
        n,f = fun(b)
        num,required=signs(n,f)
        assert required == set(product(range(n),range(2)))
        if b==0:
            assert n==0 and num==(name=='storageAccess')
        print(f'{name} b={b}: {n} bits, {num} accepting inputs, {len(required)} forced literal labels.')

for m in range(8):
    n=1<<m
    accepted,required=signs(2*m, lambda v: (v>>m)==(v&(n-1)))
    assert accepted==n and len(required)==4*m
    for a,b in product(range(n),repeat=2):
        # In stage i the paths test x_i, y_i and one always-on edge.
        path_count = value = 1
        for i in range(m):
            x=(a>>i)&1
            y=(b>>i)&1
            path_count*=1+x+y
            value*=x+y-1
        assert (a==b)==(path_count%2==1)==(value!=0)
        assert all((a==b)==(value%p!=0) for p in (2,3,5))

    # Outside the left m-bit block a single unequal frozen pair gives
    # the zero row. Matching outside it leaves an identity matrix.
    rows={tuple(tail and x==y for y in range(n)) for x in range(n) for tail in (False, True)}
    assert len(rows)==n+1 and {sum(row) for row in rows}=={0,1}
    assert len({row.index(True) for row in rows if any(row)})==n
    if m==1:
        assert 3**16>2**25
    if m in (1,2,7):
        print(f'Equality on {m} pairs: {2*m} bits, {4*m} polarities. Left block with a spare pair: {len(rows)} rows, {n} diagonal ones.')

# Integer comparisons after moving the negative term and squaring.
def compare(b):
    m = 1<<b
    equal = 729*b*b*(m-1) - 10000*(2*b+1)**2
    lookup = 729*b*b*m**3 - 10000*(b+(3*b+1)*m)**2
    return equal,lookup

for b in range(1,513):
    equal,lookup=compare(b)
    assert (equal>0)==(b>=7) and (lookup>0)==(b>=8)
    assert equal!=0 and lookup!=0
for b in (6,7,8):
    a,c=compare(b)
    print(f'b={b}: signed comparisons for twoEqualWords {a}, storageAccess {c}.')
print('Both crossover tests passed for b=1..512. Positive means the printed bound beats the number of bits.')
