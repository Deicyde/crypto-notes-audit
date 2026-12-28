"""Finite probes of the proposed wrapper, using only integer arithmetic."""
from itertools import product


def star(t):
    # Exact for all values tested. Stop at the first tower >= t.
    value = 1
    count = 0
    while t > value:
        count += 1
        value = 1 << value
    return count


def size_case(c, h, D, K0, n, d, t):
    assert 2 <= n <= t <= n**d
    lam, s = n.bit_length(), t.bit_length()
    m = ((D+1)*t + star(t)-1) // star(t)
    E = (c+1)*h + c + D + 5
    B = (E+2)*(D+1)
    A = (B+1)*(K0+1)+1
    K = 200+32*K0*(1+4*B)
    r, W = s*B, A*d*lam
    w = (r+1)*(K0+1)
    R, N = 1 << r, 1 << w
    U = 1 << (c*lam)
    bound = (U+2)**h * (1+t) + U+n+2*t+m+2
    assert D*t <= m*star(t) and 1 <= m <= (D+1)*t
    assert n+t+m+4 <= R and (t+1)**2 < R and bound**D < R
    assert r <= w < A*s <= W and (R+1)**K0 <= N and (R-1).bit_length() == r
    assert 20*s+60+32*K0*(m+r)+5 <= K*m
    return m, r, w, W


def reads(n, t, m, r, w, W, dense):
    R, N = 1 << r, 1 << w
    L = n+m+3
    assert L < R <= N and 2*N <= 1 << W
    checked = 0
    for u in (0, (t+1)**2-1, R-1, R, (1 << W)-1):
        # x has only legal entries. y has high bits set, irrespective of validity.
        def data(i):
            if i < n:
                return (1+i) % n
            if i < n+m:
                return (1 << W)-1 - ((i-n) % R)
            return 0

        def raw(i):
            if i < 2:
                return (n, t)[i]
            if i == L-1:
                return u
            return data(i-2)

        # Probe stores at the relocated ends and one interior virtual address.
        stores = {N: 1, N+N//2: N-1, 2*N-1: N-2}

        def memory(i):
            return stores.get(i, data(i))

        assert raw(L-1) == u
        indices = range(N) if dense else {
            0, 1, 2, 3, n+2, n+3, L-2, L-1, L, L+1, R-2, R-1, R, N-1
        }
        for j in indices:
            if not 0 <= j < N:
                continue
            # Definition of the explicit padded list, with zero-default reads.
            want = (n, u % R, t)[j] if j < 3 else data(j-3) % R if j < L else 0
            if j < 3:
                library = (raw(0), raw(L-1) & (R-1), raw(1))[j]
                inplace = (n, u & (R-1), t)[j]
            else:
                library = raw(j-1) & (R-1) if j < L else 0
                inplace = memory(j-3) & (R-1) if j < R-1 else 0
            assert library == inplace == want
            checked += 1
        if u % R:
            assert raw(L-1) % R != data(L-3) % R  # dropping the j=L guard changes the result
    return checked


def operations(w, W, a, b):
    def words(k):
        mask = (1 << k)-1
        div = a//b if b else 0
        rem = a % b if b else a
        return tuple(x & mask for x in (a+b, a-b, a*b, div, rem, a & b, a | b,
                                        a ^ b, a << b, a >> b, int(a < b)))

    def narrow(x):
        return x & ((1 << w)-1)

    assert words(w) == tuple(map(narrow, words(W)))
    assert narrow(a-words(W)[3]*b) == words(w)[4]


def main():
    sizes = small_reads = large_reads = ops = 0
    for n, d in product((2, 3, 4, 7, 8, 15, 16, 17, 31, 32, 63, 64), (1, 2, 3, 6, 11)):
        ts = {n, n**d, (n**d + n)//2, 65535, 65536, 65537}
        ts.update(1 << j for j in range(n.bit_length()-1, (n**d).bit_length()))
        for t in sorted(ts):
            if not n <= t <= n**d:
                continue
            for c, h, D, K0 in ((1, 0, 0, 1), (1, 2, 1, 2), (3, 4, 3, 5)):
                m, r, w, W = size_case(c, h, D, K0, n, d, t)
                sizes += 1
                if t in (n, n**d, 65536, 65537):
                    for physical in (W, W+17):
                        large_reads += reads(n, t, m, r, w, physical, False)

    # Independently test every available virtual address at small artificial widths.
    # These are layout tests only. They need not satisfy the tester's size premise.
    for n, m, r in product(range(2, 8), range(1, 9), range(3, 7)):
        if n+m+4 <= 1 << r and (n+1)**2 <= 1 << r:
            small_reads += reads(n, n, m, r, r+1, r+2, True)
    for w in range(1, 6):
        for W, a, b in product((w+1, w+4), range(1 << w), range(1 << w)):
            operations(w, W, a, b)
            ops += 1
    print(f"clock and resource tuples checked: {sizes}")
    print(f"sparse layout observations at claimed scales: {large_reads}")
    print(f"layout observations covering every address at reduced widths: {small_reads}")
    print(f"two-width operand tuples checked for all eleven operations: {ops}")


if __name__ == "__main__":
    main()
