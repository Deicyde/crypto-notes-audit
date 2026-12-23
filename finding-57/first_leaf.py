"""Check the input bit, absolute loss and relative loss for the first leaf.

The set argument on the other N-1 positions is proved in Exceptions.md.
All calculations here are exact. No floating-point approximation to the
near-one conditional fraction or the tiny ambient fraction is used.
"""
if not __debug__:
    raise RuntimeError("Run without Python optimization.")

from fractions import Fraction


def root_check(k):
    """Enumerate columns and all downward shifts for this root."""
    M = 1 << k
    low = [q for q in range(2*M) if q == 0 or q > M]
    assert len(low) == M
    assert set(low).isdisjoint(range(1, M))  # Safe.root requires q = p.
    assert all((((2*M - q) >> k) & 1) == (q not in low)
               for q in range(2*M))
    assert all(((2*M - p) >> k) & 1 for p in range(1, M))
    # Under an empty certificate on the other coordinates, the root
    # can shift precisely when it has a strictly smaller positive value.
    keeps = {p for p in range(1, M)
             if any(1 <= p - t < M for t in range(1, p+1))}
    assert keeps == set(range(2, M))
    assert not any(0 <= 0 - t < M for t in range(1, M))
    assert Fraction(len(keeps) * len(low), (M-1) * M) == Fraction(M-2, M-1)
    print(f"k={k}: {len(low)}/{2*M} column potentials in triangle, "
          f"{len(keeps)}/{M-1} positive root values can shift.")


def standard(w):
    lg = (w-1).bit_length()
    k = 8*w*lg
    M = 1 << k
    n = k + 1
    N = 1 + (w+1)*n
    L = 320*n*w*w*lg
    b = max(6, w+1)
    r = L*M//2
    assert 4 <= w and n >= max(6*w, k+1) and L % (8*n*w) == 0
    # ln(2) < 7/10 by the first four terms of exp(7/10).
    assert 6000 + 4200 + 1470 + 343 > 12000
    assert 10*L >= 22*n*w*w * 7*(4*N*L+4).bit_length()
    assert 2*w*(4*N+2)**w <= M
    assert 2*(1 << (w-3)) * 4 == 1 << w
    assert (4*N*L+4)**w > 2
    assert w < b <= N-1 and r >= 128*b and M-1 < r
    # |T| / |all| = ((M-1)/(LM)) (1+2/r^b) 2^(1-N).
    # Use 1+2/r^b < 2. No need to construct |all| = (LM)^N.
    assert r**2 > 2 and b >= 2
    assert 2*(M-1) < L*M
    assert N > w
    assert 0 < M-2 < M-1
    assert (1 << (k-1)) < M-1  # conditional gap exceeds 1-2^(1-k)
    print(f"w={w}, k={k}, N={N}, L={L}, b={b}. Game and two-score conditions pass.")
    print(f"  All triangle rows have fraction < 2^-{N-1} of the full space.")
    print(f"  Filters differ on > 1 - 2^-{k-1} of the triangle's rows.")
    if w == 4:
        s = r**b + 2
        projected = Fraction((M-1) * s, L*M * r**b * 2**(N-1))
        gap = Fraction((M-2) * s, L*M * r**b * 2**(N-1))
        assert 0 < gap < projected < Fraction(1, 2**(N-1))
        assert gap / projected == Fraction(M-2, M-1)
        assert 2**344 * projected < 1 < 2**345 * projected
        print("  Fraction in the triangle where filters differ:", gap / projected)
        print("  All triangle rows together occupy between 2^-345 and 2^-344.")
        print("  Per-node row allowance:", Fraction(2, 2**w))
        print("  Floor of the row score limit:", M // (w*(4*N+2)**w))


if __name__ == "__main__":
    for exponent in (2, 3, 5, 8, 10):
        root_check(exponent)
    for width in (4, 5, 6, 12, 24, 48, 160, 512):
        standard(width)
