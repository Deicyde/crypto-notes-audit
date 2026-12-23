"""Finite checks of Fragments.md and Copies.md. Run with Python 3.10 or later."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product

if not __debug__:
    raise RuntimeError("Run without -O to enable assertions.")


def fragment_step():
    # Three elements, every positive support, two possible nonzero masses per set.
    # Unit denominator 8*r^3. Containment cap r^(-j), inclusion p=64/r=1/2.
    r = 128
    den = 8*r**3

    def caps(mu):
        for t in range(8):
            assert sum(z for u, z in mu.items() if t & u == t)*r**t.bit_count() <= den

    attempts = changes = laws = 0
    for choices in product(range(3), repeat=7):
        mu = {u: a*r**(3-u.bit_count()) for u, a in enumerate(choices, 1) if a}
        if not mu:
            continue
        laws += 1
        caps(mu)
        b = max(u.bit_count() for u in mu)
        failed = lost = 0
        for x in range(8):
            attempts += 1
            left = Counter()
            discarded = 0
            for S in mu:
                t = min((u & ~x for u in mu if not u & ~(x | S)),
                        key=lambda y: (y.bit_count(), y))
                y = x | t
                witness = min(u for u in mu if not u & ~y)
                assert not (t & ~witness) and x == y & ~t and t & S == t
                changes += bool(t & ~x and witness != S)
                if 2*t.bit_count() > b:
                    discarded += mu[S]
                else:
                    left[t] += mu[S]
            caps(left)
            assert sum(left.values()) + discarded == sum(mu.values())
            lost += discarded
            failed += discarded*2**b > den
        assert lost*4**b <= 8*den and failed*2**b <= 8
    assert changes > 0
    print(f"Subprobabilities: {laws} laws, {attempts} attempts, {changes} changed witnesses.")


def one_symbol():
    # Two coordinates, two symbols. Every nonempty family of consistent
    # nonempty partial words. Replace Bernoulli pair sampling one cell at a time.
    valid = [u for u in range(1, 16) if (u & 3) != 3 and (u & 12) != 12]
    assert len(valid) == 8
    raw = [(i, F(2**(2-i.bit_count()), 9)) for i in range(4)]  # inclusion 1/3
    single = [(1, F(1, 2)), (2, F(1, 2))]
    strict = 0
    for mask in range(1, 1 << len(valid)):
        requests = [t for j, t in enumerate(valid) if mask >> j & 1]
        pr = []
        for left, right in [(raw, raw), (single, raw), (single, single)]:
            pr.append(sum(p*q for (a, p), (b, q) in product(left, right)
                          if any(t & (a | b << 2) == t for t in requests)))
        assert pr[0] <= pr[1] <= pr[2]
        strict += pr[0] < pr[-1]
    print(f"One-symbol replacements: 255 families, {strict} strict improvements.")


def injections():
    # Legal fresh-number parameters n=24, w=2 with the maximum blocked count.
    n, w = 24, 2
    available = range(4*w, n)
    maps = tuple(permutations(available, 3))
    for a in range(4):
        for js in combinations(range(3), a):
            counts = Counter(tuple(u[j] for j in js) for u in maps)
            assert len(set(counts.values())) == 1
            assert max(counts.values())*n**a <= len(maps)*2**a
    print(f"Uniform injections: {len(maps)} maps, all eight prescribed-coordinate sets.")


def parameters(w):
    ell = (w-1).bit_length()
    k, n = 8*w*ell, 8*w*ell+1
    N = 1+(w+1)*n
    L, C = 320*n*w*w*ell, 32768*w*ell
    assert n >= 12*w and n*C <= L and N < 20*w**3
    h = 16*w*ell
    widths = []
    b = 2*w
    while b:
        widths.append(b)
        b //= 2
    s = len(widths)
    assert s <= ell+2
    assert sum((h+b-1)//b for b in widths) < 2*h+s <= 33*w*ell
    assert sum(F(1, 2**b) for b in widths) < 1
    for orig in (True, False):
        c = F(w, 128) if orig else F(2)
        core, last = (L, L) if orig else (C, n*C)
        Q = (1+w*n)*core+n*last
        # q*delta after cancellation of M.
        qdelta = 2*n*c/L if orig else 4*c/C
        assert 64*qdelta*(2*h+s) <= 1
        assert c*(Q+1) <= 2**(15*ell)
        assert s*(c*(Q+1))**w <= 2**h
        assert (c*(2*N+1))**w*w <= 2**(k//2)
        sizes = [core]*(w+1) + [last]
        layers = [1]+[n]*(w+1)
        W = sizes[0] + n*sizes[-1] + sum(
            a*b*la*lb for a, b, la, lb in zip(layers, layers[1:], sizes, sizes[1:]))
        if orig:
            assert W == L+n*L**2+w*n*n*L**2+n*L
        else:
            assert W == C+n*C**2+(w-1)*n*n*C**2+n**3*C**2+n*n*C
        m = W*(k+2)
        K = k+2+(w+2).bit_length()
        assert 2*2**k*(w+3) < 2**K
        # 3W gates suffice. Var cardinality is 12 times volume.
        max_vars = 12*(4*W+1)*(K+1)
        assert max_vars*2**((k+2)//3)+1 <= 2**(k//2)
        label = 'published' if orig else 'modified'
        print(f"w={w}, {label}: W={W}, input bits={m}, 64 q delta (2h+s)={64*qdelta*(2*h+s)}")


if __name__ == "__main__":
    fragment_step()
    one_symbol()
    injections()
    for w in (256, 257, 512, 1025, 4096):
        parameters(w)
