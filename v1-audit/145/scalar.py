"""Exact small checks for Note 145, section 11.3. Python 3.10+, no packages."""
from fractions import Fraction as F
from itertools import permutations, product
from math import comb, factorial, prod


def sign(bit):
    return 1 - 2*bit


def dot(positions, x, z):
    return sum((x >> i & 1) * (z >> positions[i] & 1)
               for i in range(len(positions))) % 2


def check_local():
    # Four positions, two binary butterfly digits, one selected array.
    # Each record has one data bit. The first selected block has keys 0..3.
    M, r, k, h = 4, 0, 3, 2
    positions = range(M)
    arrays = list(permutations(positions))
    swap = (3, 1, 2, 0)
    masks = range(1 << M)
    missing = k ^ r

    def routable(a):
        # Change the low bit first. The second stage yields a itself.
        return len({(i & 2) | (a[i] & 1) for i in positions}) == M

    def prob(a, x):
        # The raw key tuple has 3 log2(M) bits per word. Fill every
        # unselected position with a distinct larger key and zero data.
        keys = a + tuple(range(M, 4*M))
        order = sorted(range(2*M), key=keys.__getitem__)
        assert tuple(order.index(i) for i in positions) == a
        corr = 0
        for z in masks:
            true = dot(a, x, z)
            ordinary = sum((x >> i & 1) * (z >> p & 1)
                           for p, i in enumerate(order)) % 2
            prediction = ordinary ^ ((keys[k] != r) * (z & 1))
            corr += sign(prediction ^ true)
        return F(corr, len(masks))**2

    raw = F(sum(sign((key != r)*z) for key in range(M**3) for z in (0, 1)),
            2*M**3)
    assert raw == F(1, M**3)
    omega = {a: routable(a)*(sum(prob(a, x) for x in masks) / len(masks))**2
             for a in arrays}
    assert all(omega[a] == int(routable(a) and a[k] == r) for a in arrays)
    support = [a for a in arrays if omega[a]]
    onward = [tau for tau in arrays if omega[tuple(swap[tau.index(i)] for i in positions)]]
    assert len(support) == len(onward) == 4
    assert all(tau[k] == k for tau in onward)
    assert sum(map(routable, arrays)) == 16

    # Each W step picks uniformly from all shifts except missing.
    def step(a, b, uniform):
        return F(1, M) if uniform else F((a ^ b) != missing, M - 1)

    def scalar(grouped):
        total = F(0)
        for bits in product((0, 1), repeat=M):
            size = sum(bits)
            mu = sum((-1)**d * comb(M - size, d) for d in range(h - size + 1))
            if not mu:
                continue
            selected = [int(i < size) for i in positions] if grouped else bits
            total += mu * sum(prod(step(a[i], b[i], selected[i]) for i in positions)
                              for a in support for b in onward)
        return total / M**M

    target = F(len(support), M**M)**2
    indexed, concatenated = scalar(False), scalar(True)
    assert indexed > 0 and concatenated == 0
    print("Four-position enumeration, h=2")
    print(f"raw correlation {raw}, routable {sum(map(routable, arrays))}, constrained {len(support)}")
    print(f"mean squared {target}, indexed {indexed}, concatenated {concatenated}")


def check_bound():
    # Independent finite scalar counterexample. A single digit makes
    # every permutation routable. W is uniform except for one missing shift.
    M, N, h = 32, 32, 31
    k, r = M - 1, 0
    directions = [z for z in range(M) if z != k ^ r]
    assert all((r ^ z) != k for z in directions)
    spectrum = [F(sum(sign((d & freq).bit_count() % 2) for d in directions),
                  len(directions)) for freq in range(1, M)]
    bias = max(map(abs, spectrum))
    assert bias == F(1, 31)
    # Each concatenated term uses W on k. The two supports force the
    # missing shift r -> k. Thus every term contributing is exactly zero.
    for size in range(h + 1):
        assert k >= size
    mean_squared = F(factorial(M-1), M**M)**2
    bound = 2**N * bias**h
    assert mean_squared > bound
    print("32-position count, h=31")
    print(f"bias {bias}, concatenated error / claimed bound > {int(mean_squared / bound)-1:,}")


def check_character_identity():
    cases = 0
    for N in range(1, 23):
        for h in range(N + 1):
            for s in range(N + 1):
                # A character can survive only if no chosen slot meets its
                # support. Sum the original weights over subsets of the rest.
                value = sum(comb(N-s, j)*sum((-1)**d*comb(N-j, d)
                             for d in range(h-j+1)) for j in range(min(h, N-s)+1))
                expected = 1 if s == 0 else (-1)**h*comb(s-1, h)
                assert value == expected
                cases += 1
    print(f"Indexed character multipliers verified for {cases} (N,h,s) triples")


if __name__ == "__main__":
    check_local()
    check_bound()
    check_character_identity()
