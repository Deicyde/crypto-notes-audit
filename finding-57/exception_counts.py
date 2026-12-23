"""Note 177. Check the exception counts and the extension of finding 57."""
if not __debug__:
    raise RuntimeError("Run without Python optimization.")

from collections import Counter
from itertools import combinations, islice, product
from operator import itemgetter


def small_case():
    """Use the actual six-position example, with the original r = 6."""
    r, b = 6, 6
    edges = tuple(combinations(range(4), 2))
    special = [tuple(0 if i in e else r + 1 for e in edges) for i in range(4)]
    high = list(islice(product(range(r + 1, 2*r), repeat=b), r**b - b*r**(b-1) + 4))
    prefix = special + high
    for i in range(b):
        block = [v[:i] + (0,) + v[i:] for v in product(range(1, r+1), repeat=b-1)
                 if v != (1,)*(b-1)]
        prefix.extend(block)
        # Choose one special row sharing this zero. All the selected rows
        # have equal weights. Check every prescription on every other slot.
        cert = block + [next(v for v in special if v[i] == 0)]
        assert len(cert) == r**(b-1) and all(v[i] == 0 for v in cert)
        for j in range(1, b):
            for coords in combinations([t for t in range(b) if t != i], j):
                counts = Counter(map(itemgetter(*coords), cert))
                assert max(counts.values()) <= r**(b-1-j)
    assert len(prefix) == len(set(prefix)) == r**b + 2
    # A uniform selection on the unfixed prefix would have to retain at
    # least r^b rows. Every retained pair of special rows costs a distinct
    # ordinary deletion to make the corresponding zero count small enough.
    assert all(v.count(0) <= 1 for v in prefix[4:])
    limit = len(prefix) // r
    base = [sum(x[i] == 0 for x in prefix[4:]) for i in range(b)]
    assert base == [limit - 1]*b
    for t in range(5):
        for chosen in combinations(special, t):
            needed = sum(max(0, base[i] + sum(v[i] == 0 for v in chosen) - limit)
                         for i in range(b))
            assert needed > t - 2
    # No nonempty partial assignment of nonzero labels to a proper
    # subset of the prefix has enough completions, even before any pruning.
    checked = 0
    for j in range(1, b):
        for coords in combinations(range(b), j):
            tally = Counter(tuple(v[i] for i in coords) for v in prefix)
            for vals, count in tally.items():
                if 0 not in vals:
                    assert count < r**(b-j)
                    checked += 1
    assert all(0 in x for x in prefix if x not in high)
    assert all(0 not in x for x in high)
    print("Six positions, r=6. Distinct nonzero partial assignments checked:", checked)
    print("Attainment with 1 to 5 positions allowed:", len(prefix)-len(high), "pass,", len(high), "fail")
    print("Shiftability with 1 to 5 positions allowed: 0 pass,", len(prefix), "fail")


def game_case(w):
    """Exact integer comparisons at selected paper parameters, no huge lists."""
    lam = (w-1).bit_length()
    k = 8*w*lam
    n, M = k+1, 2**k
    N, L = 1+(w+1)*n, 320*n*w*w*lam
    assert n >= max(6*w, k+1) and L % (8*n*w) == 0
    # ln(2) < 7/10, since four Taylor terms already put exp(7/10) above 2.
    assert 6000 + 4200 + 1470 + 343 > 12000
    assert 10*L >= 22*n*w*w * 7*(4*N*L+4).bit_length()
    assert w*(4*N+2)**w <= M  # One score value is permitted in Lemma 4.2.
    b = max(6, w+1)
    r = L*M//2
    assert w < b <= N and r >= 8*n*w >= 128*b
    H = r**b - b*r**(b-1) + 4
    S = H + b*r**(b-1) - 6 + 4
    assert S == r**b+2 and 0 < H <= (r-1)**b
    for m in range(1, b):
        assert m*r**(m-1) < r**m  # At least one low label fixed.
        assert (r-1)**m + (4 if m >= 3 else 0) < r**m  # Some high fixed.
    # Compare counts directly with 127/128 of X and the ambient budgets.
    assert 128*H > 127*S
    assert H < r**b
    assert (S << w) < (r**b << N)
    assert (S << (w-1)) < (r**b << N)
    print(f"w={w}, N={N}, active positions={b}: game and score assumptions pass.")
    print(f"  Uniform failures inside X: attainment > 127/128, shifting = 1.")
    print(f"  All of X has ambient measure < 2^-{N-1}. Both exception budgets hold.")


if __name__ == "__main__":
    small_case()
    for width in (4, 5, 6, 12, 24, 48):
        game_case(width)
