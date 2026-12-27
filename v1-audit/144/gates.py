"""Small exhaustive and boundary checks for Note 144. Python 3.10+."""
from functools import lru_cache
from itertools import product


@lru_cache(None)
def coordinates(n):
    return tuple(sum(((x >> i) & 1) << x for x in range(1 << n)) for i in range(n))


def shift(f, d, n):
    result = f
    for i, mask in enumerate(coordinates(n)):
        if d >> i & 1:
            result = ((result & mask) >> (1 << i)) | ((result << (1 << i)) & mask)
    return result


def derivatives(f, n):
    allones = (1 << (1 << n)) - 1
    changed = f
    for d in range(1, 1 << n):
        # Gray order moves by just one basis vector.
        j = (d & -d).bit_length()-1
        step, mask = 1 << j, coordinates(n)[j]
        changed = ((changed & mask) >> step) | ((changed << step) & mask)
        if f ^ changed in (0, allones):
            return False
    return True


def xors(xs):
    ans = [0]
    for x in xs:
        ans += [v ^ x for v in ans]
    return ans


def normalized(m):
    n = 2*m
    x = coordinates(n)
    live = total = 0
    # All coefficients of earlier products in both wires and in the output.
    for taps in product(*(range(1 << i) for i in range(m) for _ in range(2))):
        gates = []
        for i in range(m):
            v = xors(gates)
            gates.append((x[2*i] ^ v[taps[2*i]]) & (x[2*i+1] ^ v[taps[2*i+1]]))
        for mask, f in enumerate(xors(gates)):
            used = mask
            for i in reversed(range(m)):
                if used >> i & 1:
                    used |= taps[2*i] | taps[2*i+1]
            actual = derivatives(f,n)
            assert actual == (used == (1 << m)-1)
            total += 1
            live += actual
    print('even n', n, 'normalized descriptions', total, 'full-dimension dispersers', live)


def spaces(n):
    # Affine flats, including all translations, represented as bit masks.
    subs = {1}
    for k in range(n+1):
        yield k, {(shift(f,x,n), f) for f in subs for x in range(1<<n)}
        subs = {f | shift(f,d,n) for f in subs for d in range(1<<n) if not (f >> d & 1)}


def directional(n):
    affines = list(spaces(n))
    whole = (1 << (1 << n))-1
    # A nonzero derivative constant on an affine flat means its *direction*
    # is nonzero. Either value, zero or one, is forbidden on that flat.
    def valid(f, pairs, tangent):
        for d in range(1,1<<n):
            df = f ^ shift(f,d,n)
            for aset, subspace in pairs:
                if tangent and not (subspace >> d & 1):
                    continue
                if df & aset in (0,aset):
                    return False
        return True
    counts = []
    for k, pairs in affines:
        cnt = 0
        for f in range(whole+1):
            actual = valid(f,pairs,False)
            along = valid(f,pairs,True)
            assert (actual == along) == (n == 0 or k > 0)
            if k == n:
                assert actual == derivatives(f,n)
            cnt += actual
        counts.append(cnt)
    print('all truth tables n',n,'counts for k=0..n',counts)


def endpoints():
    for n in range(2,13):
        xs = coordinates(n)
        r = n % 2
        if r:
            f, start = xs[0] & xs[1] & xs[2], 3
        else:
            f, start = 0, 0
        for i in range(start,n,2):
            f ^= xs[i] & xs[i+1]
        assert derivatives(f,n)
    a,b,c = coordinates(3)
    f = (a & b) ^ (a & c)
    assert shift(f,6,3) == f and not derivatives(f,3)
    print('sharp endpoint examples n=2..12 passed, odd converse rejected at n=3')


if __name__ == '__main__':
    assert __debug__
    for n in range(5):
        directional(n)
    for m in range(1,5):
        normalized(m)
    endpoints()
