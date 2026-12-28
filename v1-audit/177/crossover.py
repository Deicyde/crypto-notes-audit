"""Compare Note 177's proven upper and lower bounds using exact integers."""


def clog(x):
    """Ceiling of log base 2 on positive integers."""
    assert x > 0
    result = (x - 1).bit_length()
    assert x <= 2**result and (result == 0 or 2**(result - 1) < x)
    return result


def compare(w):
    ell = clog(w)
    k = 8 * w * ell
    n = k + 1
    L = 320 * n * w**2 * ell
    N = 1 + (w + 1) * n
    K = k + 2 + clog(w + 3)

    # The two Turn × Fin L summands of Gate include the last choice.
    inner = 1 + w * n
    A = inner * L * n
    S = (A + 1) * L
    W = S + n * L
    G = 2 * S + A
    assert W == L + n * L**2 + w * n**2 * L**2 + n * L
    assert G == S + (S + A)
    volume = (W + G + 1) * (K + 1)
    variables = 12 * volume
    upper = 700 * volume
    lower = 2**(w - 3)
    assert 0 < 2 * 2**k * (w + 3) < 2**K
    assert volume <= 15 * W * (k + 2)
    assert W * (k + 2) <= (16 * w * ell)**10
    if w < 138:
        assert lower < upper
    else:
        assert 7 * upper < 6 * lower
        assert w >= 4 and n >= 6 * w and k < n and L % (8 * n * w) == 0
        # ln(x) <= 11 ell ln(2) < 11 ell.
        assert 0 < 4 * N * L + 4 <= 2**(11 * ell)
        assert 22 * n * w**2 * (11 * ell) <= L
        denominator = w * (4 * N + 2)**w
        B = 2**((k + 2) // 3)
        assert k % 2 == 0 and 2**k <= B**3
        assert variables < lower and w - 3 + (k + 2) // 3 <= k // 2
        assert variables * B + 1 <= 2**(k // 2)
        assert 2**(k // 2) * denominator <= 2**k
        assert (variables * B + 1) * denominator <= 2**k
    if w in (137, 138):
        print(f'w={w} 2^(w-3)={lower} 700*volume={upper}')
    if w == 138:
        assert k == 8832 and k % 3 == 0
        print(f'ell={ell} k={k} n={n} L={L} N={N} K={K} variables={variables}')
        print(f'small coefficient exponent={k//3} large number exponent={2*K+11}')


if __name__ == '__main__':
    for w in range(4, 256):
        compare(w)
    print('4..137: numerical lower threshold below upper bound')
    print('138..255: lower threshold > 7/6 of upper bound, numerical hypotheses checked')
    assert 230404 < 138**3 and 22 * 11 < 320
    assert 7 * 10500 * 16**10 * 256**20 < 6 * 2**253
    assert 257**20 < 2 * 256**20
    print('Integer checks for the logarithm estimate and the induction from 256 passed')
