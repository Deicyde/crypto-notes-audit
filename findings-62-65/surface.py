"""Note 195. Exact line-restriction ranks on the first 64-sheet surface."""
from collections import defaultdict,Counter
from math import comb

if not __debug__:
    raise RuntimeError('Run without Python optimization.')

q,h = 64,8

def reduce_power(i):
    # The representative of a power as a function on the full field.
    return 0 if i == 0 else 1 + ((i-1) % (q-1))

def binary_rank(rows):
    pivots = {}
    for row in rows:
        while row:
            i = row.bit_length()-1
            if i not in pivots:
                pivots[i] = row
                break
            row ^= pivots[i]
    return len(pivots)

def weights(a,b,c):
    return ((a+h*c)%(q-1),(b+c)%(q-1))

def rank_test(d):
    # A row polynomial x^a y^b w^c has a <= d. Substitute w=z+x^h y.
    groups = defaultdict(list)
    for a in range(d+1):
        for b in range(q):
            for c in range(q):
                groups[weights(a,b,c)].append((a,b,c))
    rank = origin = 0
    blocks = Counter()
    for key,terms in groups.items():
        rows = defaultdict(int)
        observe = []
        for col,(a,b,c) in enumerate(terms):
            if a == b == 0:
                observe.append(1<<col)
            for i in range(c+1):
                if comb(c,i)%2 == 0: continue
                out = (reduce_power(a+h*i),reduce_power(b+i),c-i)
                assert weights(*out) == key
                if out[1] > d:
                    rows[out] ^= 1<<col
        r = binary_rank(rows.values())
        blocks[len(terms),r] += 1
        rank += r
        origin += binary_rank([*rows.values(),*observe])-r
    assert len(groups) == (q-1)**2
    n = (d+1)*q*q
    return n,rank,n-rank,origin,blocks

if __name__ == '__main__':
    for d in (0,1,2,3,4,5,6,7,8,16):
        n,r,dim,origin,blocks = rank_test(d)
        explicit = sum(min(d+1-i, d+1) for i in range(min(8,d+1)))**2
        assert dim >= explicit
        print(f'd={d:2}, coefficients={n:5}, constraints rank={r:5}, solution dimension={dim:5}, origin rank={origin:2}, explicit family={explicit:5}')
        if d == 16:
            print('Block counts by (columns, rank):',sorted(blocks.items()))
