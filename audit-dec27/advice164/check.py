"""Small exact checks of all-basis classes, index decoding and correlations."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, prod

# Binary polynomial coefficients, lowest bit first.
POLY = {2: 0b111, 3: 0b1011, 4: 0b10011, 5: 0b100101, 6: 0b1000011, 7: 0b10000011}


def field(n):
    q = 1 << n

    def multiply(x, y):
        ans = 0
        while y:
            if y & 1:
                ans ^= x
            x <<= 1
            if x >= q:
                x ^= POLY[n]
            y >>= 1
        return ans

    table = [[multiply(x,y) for y in range(q)] for x in range(q)]
    assert all(len(set(row)) == q for row in table[1:])
    return table


def linear(cols):
    image = [0]
    for c in cols:
        image += [a ^ c for a in image]
    return image


def normal(n, table):
    for x in range(1, 1 << n):
        cols = []
        for _ in range(n):
            cols.append(x)
            x = table[x][x]
        image = linear(cols)
        if len(set(image)) == 1 << n:
            return {x:j for j,x in enumerate(image)}
    raise AssertionError


def encode(rows):
    start = rows.index(min(rows))
    rows = rows[start:] + rows[:start]
    free = sorted(rows)
    rank = sum(comb(r,i+1) for i,r in enumerate(free))
    free.pop(0)
    for r in rows[1:]:
        index = free.index(r)
        rank = len(free)*rank + index
        free.pop(index)
    return rank, rows


def decode(n, rank):
    subset, perm = divmod(rank, factorial(n-1))
    cap = 1 << n
    free = []
    for j in range(n,0,-1):
        lo, hi = j-1, cap
        while hi-lo > 1:
            mid = (hi+lo)//2
            if comb(mid,j) <= subset:
                lo = mid
            else:
                hi = mid
        free.append(lo)
        subset -= comb(lo,j)
        cap = lo
    assert subset == 0
    free.reverse()
    rows = [free.pop(0)]
    while free:
        i,perm = divmod(perm, factorial(len(free)-1))
        rows.append(free.pop(i))
    return rows


def bit(table, inv, fields):
    ans = 1
    for field in fields:
        ans = table[ans][field]
    return inv[ans] & 1


def all_bases(n):
    q = 1 << n
    table = field(n)
    coord = normal(n,table)
    sigs, codes = {}, Counter()
    tests = list(combinations_with_replacement(range(n),5))
    functions = {}
    for cols in permutations(range(1,q),n):
        image = linear(cols)
        inv = {x:i for i,x in enumerate(image)}
        if len(inv) != q:
            continue
        # Given just n-1 columns, choose a canonical last vector. One
        # extra bit specifies the true readout on this auxiliary vector.
        span = set(image[:q//2])
        auxiliary = next(j for j in range(1,q) if j not in span)
        extension = inv[auxiliary] & 1
        virtual = linear(cols[:-1] + (auxiliary,))
        assert all((inv[x]&1) == ((j&1) ^ (extension if j >= q//2 else 0))
                   for j,x in enumerate(virtual))
        # Symmetry and multilinearity make these unit-tuple values complete.
        sig = sum(bit(table, inv, (cols[i] for i in t)) << j for j,t in enumerate(tests))
        rows = [sum(((coord[x] >> k) & 1) << j for j,x in enumerate(cols)) for k in range(n)]
        code,canon = encode(rows)
        assert 0 <= code < comb(q,n)*factorial(n-1)
        assert decode(n,code) == canon
        assert sigs.setdefault(sig,code) == code
        codes[code] += 1
        if n <= 3 and sig not in functions:
            bits = bytes(bit(table, inv, (image[i] for i in idx)) for idx in product(range(q),repeat=5))
            functions[sig] = int.from_bytes(bits, 'little')
    gl = prod(q-(1 << j) for j in range(n))
    assert len(codes) == len(sigs) == gl//n
    assert set(codes.values()) == {n}
    print(f"N={n} ordered bases={gl} distinct functions={len(sigs)} "
          f"representatives per function={n} index slots={comb(q,n)*factorial(n-1)}")
    if n <= 3:
        rho = [q**5 - 2*(a^b).bit_count() for a,b in combinations(functions.values(),2)]
        assert min(rho) >= 0 and max(rho) < q**5
        print(f"N={n} direct truth-table pairs={len(rho)} max correlation={max(rho)}/{q**5}")


def rank(rows):
    pivots = {}
    for r in rows:
        while r:
            j = r.bit_length()
            if j not in pivots:
                pivots[j] = r
                break
            r ^= pivots[j]
    return len(pivots)


def near(n):
    q = 1 << n
    table = field(n)
    shift = [x ^ (2 if x&1 else 0) for x in range(q)]
    assert all(shift[shift[x]] == x and ((x ^ shift[x]) & 1) == 0 for x in range(q))
    # The first coordinate is preserved by the involution.
    def rows(cols):
        return [[sum((table[s][table[u][v]]&1) << j for j,v in enumerate(cols))
                 for u in cols] for s in range(q)]
    left = rows([1 << i for i in range(n)])
    right = rows([shift[1 << i] for i in range(n)])
    triples = Counter({(1,1):1})
    for _ in range(3):
        nxt = Counter()
        for (s,t),count in triples.items():
            for u,v in enumerate(shift):
                nxt[table[s][u], table[t][v]] += count
        triples = nxt
    assert sum(triples.values()) == q**3
    num = sum(count * ((q*q) >> rank([a^b for a,b in zip(left[s],right[t])]))
              for (s,t),count in triples.items())
    assert abs(32*num-q**5) <= 32*16*q**4
    if n <= 4:
        def sign(xs):
            u = v = 1
            for x in xs:
                u, v = table[u][x], table[v][shift[x]]
            return 1-2*((u^v)&1)
        assert num == sum(sign(xs) for xs in product(range(q), repeat=5))
    print(f"N={n} rank-one change correlation={num}/{q**5}")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    for n in range(2,5):
        all_bases(n)
    for n in range(2,8):
        near(n)
