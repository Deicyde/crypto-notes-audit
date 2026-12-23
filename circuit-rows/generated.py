"""Finite cross-checks for Generated.md and Protection.md. Python 3 standard library."""
from collections import Counter
from itertools import combinations, product
from operator import itemgetter

if not __debug__:
    raise RuntimeError("Run without -O so that assertions are enabled.")


def six_positions():
    r, s = 8, 10  # small finite analogue, also below the analytical r >= 64 bound
    H = r**6 - 6*r**5 + 4
    edges = list(combinations(range(4), 2))
    words = {}
    for j in range(6):
        for x in product(range(1, r + 1), repeat=5):
            if x != (1,)*5:
                words[x[:j] + (0,) + x[j:]] = 2
    # Class rank and lexicographic rank, computed independently of zero locations.
    for w in product(range(1, s + 1), repeat=6):
        rank = sum(w) % s
        for digit in w[:5]:
            rank = rank*s + digit - 1
        if rank < H:
            words[w] = 2
    assert len(words) == r**6 - 2
    base = [sum(w[j] == 0 for w in words) for j in range(6)]
    special = [tuple(0 if v in e else s for e in edges) for v in range(4)]
    for w in special:
        assert w not in words
        words[w] = 1
    assert len(words) == r**6 + 2 and sum(words.values()) == 2*r**6
    print(f"Six positions: r={r}, s={s}, H={H}, support={len(words)}")
    for j in range(7):
        peak = 0
        for indices in combinations(range(6), j):
            get = itemgetter(*indices) if j else lambda w: ()
            counts = Counter()
            for w, mass in words.items():
                counts[get(w)] += mass
            peak = max(peak, max(counts.values()))
        assert peak <= 2*r**(6-j)
        print(f"  {j} positions: maximum doubled mass {peak}, cap {2*r**(6-j)}")
    for t in range(5):
        for chosen in combinations(special, t):
            needed = sum(max(0, base[j] + sum(w[j] == 0 for w in chosen)
                             - len(words)//r) for j in range(6))
            assert needed == t*(t-1)//2 > t-2
    print("  All 16 choices of special words exceed their deletion budgets.")


def threshold(z, coeff, t):
    """Test sum(c_i*z_i) >= t using only OR/AND on the variable bits."""
    b = max((*coeff, t)).bit_length()
    carry = []
    for i in range(b):
        xs = carry + [(2**b-t) >> i & 1] + [
            bit for bit, c in zip(z, coeff) if c >> i & 1]
        ge = [1]
        for bit in xs:
            ge = [1] + [u or (bit and v) for u, v in zip(ge[1:] + [0], ge)]
        carry = ge[2::2]
        assert len(carry) <= len(z)+1
    return bool(carry and carry[0])


def path_check():
    # One root, two last vertices, one copy, M=2. Two Min paths.
    # Encoded words in order: start, left move, right move, left finish, right finish.
    def win(x):
        return x[0] + min(x[1]+x[3], x[2]+x[4]) >= 12

    def layer(x):
        return 2*x[0] + sum(x[1:])

    def clear(x):
        return (x[0] & ~2,) + x[1:]

    rows = {(4-p, 4+p-a, 4+p-b, 4+a, 4+b)
            for p, a, b in product(range(2), repeat=3)}
    assert len(rows) == 8
    assert all(win(x) and layer(x) == 24 for x in rows)
    target = {x for x in rows if x[0] == 3 and x[-1] == 4}
    assert len(target) == 2

    # On the layer, h is the complement of membership. Its formula below
    # extends monotonically by the same weighted thresholds as in the proof.
    def contains(x, y):
        return all((a & b) == b for a, b in zip(x, y))

    def negated_match(x, y):
        return any(layer(x) - (1 + (i == 0))*(x[i] & (1 << bit)) >= 24
                   for i in range(5) for bit in range(3) if y[i] >> bit & 1)

    winners = 0
    for x in product(range(8), repeat=5):
        B = bool(x[0] & 2)
        g = any(contains(x, y) for y in target)
        h = layer(x) > 24 or all(negated_match(x, y) for y in target)
        assert not g or B
        if layer(x) == 24:
            assert (g, h) == (x in target, x not in target)
        if win(x):
            winners += 1
            assert layer(x) >= 24
            assert h == (x not in target)
        assert win(x if g or (B and h) else clear(x)) == win(x)
    for x in target:
        assert not win(clear(x)) and win(x)
    print(f"Two-path cube: 32768 inputs, {winners} winners, all substitutions exact.")
    tests = 0
    for coeff in [(1, 2, 4, 8), (10, 7, 5, 0, 11), (0, 3, 0, 5)]:
        for bits in product(range(2), repeat=len(coeff)):
            for t in range(1, sum(coeff)+2):
                assert threshold(bits, coeff, t) == (sum(x*c for x, c in zip(bits, coeff)) >= t)
                tests += 1
    print(f"Weighted unary carry tests: {tests}")


def guards_and_shifts():
    M, L = 4, 4
    # Every possible high-bit pair at the true move, including offset endpoints.
    for j, k, p, q, B in product(range(L), range(L), range(M), range(M), range(2)):
        true_word = 2*M+p-q
        assert bool(true_word & (2*M)) ^ bool(true_word & M)
        flags = [any(B and ((a < L//2) == (b < L//2)) == same
                     and a == j and b == k and true_word & (3*M)
                     for a, b in product(range(L), repeat=2)) for same in (True, False)]
        assert sum(flags) == B and flags[0] == bool(B and (j < 2) == (k < 2))
        assert not ((j == 0) and (j == 1))
    for B, successor, p, q, q2 in product(range(2), range(3), *[range(2*M)]*3):
        encoded = [2*M+p-t if successor == i else 4*M-1 for i, t in enumerate((q, q2))]
        assert any(B and x & (2*M) for x in encoded) == bool(B)
    assert sum(bool((2*M-q) & M) for q in range(2*M)) == M
    print("Row half guards and column override verified for M=L=4.")

    M, A = 128, 16
    tests = 0
    for j in range(1, 5):
        before = tests
        for p, q in product(range((j+1)*A, M), repeat=2):
            if any(not (j < z % A < A-j) for z in (p, q, p-q)):
                continue
            old = (2*M-p, 2*M+p-q, 2*M+q)
            for u, v, step in product(range(2), range(2), (1, A)):
                x, y = p-u*step, q-v*step
                assert min(x, y) >= j*A
                assert all(j-1 < z % A < A-j+1 for z in (x, y, x-y))
                new = (2*M-x, 2*M+x-y, 2*M+y)
                for a, b in zip(old, new):
                    assert (a//A == b//A) if step == 1 else (a % A == b % A)
                assert bool(old[0] & M) == bool(new[0] & M)
                tests += 1
        assert tests > before
    print(f"Local residue and shift tests: {tests}")


def parameters(w):
    k = 8*w*(w-1).bit_length()
    n, L, M = k+1, 320*(k+1)*w*w*(w-1).bit_length(), 2**k
    N, e = 1+(w+1)*n, n+w*n*n
    m = ((n+1)*L + e*L*L)*(k+2)
    P = 4*m+N+e+32
    a = (128*P*P-1).bit_length()
    A, r = 2**a, L*M//2
    U = M//(4*A)
    assert P >= 2*m + 2*L*L+5 and P < 2**(w-3)
    assert M % (16*A) == 0 and (P+1)*A < M//8
    assert 8*(2*P+1)*P*M + 8*N*(P+1)*A*A < A*M
    assert 8*(N+1)*(2*P+1)*L*M + 8*A < 2*A*L*M
    assert U > w and r % 4 == 0 and U < r
    assert M >= 2*w*(4*N+2)**w
    assert n >= w+5 and 2*(N-w) >= 2*w
    print(f"w={w}, k={k}, n={n}, N={N}, log2 A={a}, log2 U={U.bit_length()-1}")


if __name__ == "__main__":
    six_positions()
    path_check()
    guards_and_shifts()
    for size in (160, 256, 1024):
        parameters(size)
