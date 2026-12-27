"""Exact finite checks. Only the Python standard library is used."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, gcd, lcm


def dot(u, v):
    return sum(a*b for a, b in zip(u, v, strict=True))


def basis(words, depth):
    """Orthogonalize all squarefree monomials over the genuine symbol set."""
    out = []
    for degree in range(depth+1):
        for indices in combinations(range(max(words).bit_length()), degree):
            v = [int(all(x >> i & 1 for i in indices)) for x in words]
            for u in out:
                a, b = dot(u, u), dot(v, u)
                v = [a*x-b*y for x, y in zip(v, u, strict=True)]
                g = gcd(*v)
                if g:
                    v = [x//g for x in v]
            if any(v):
                assert all(dot(v, u) == 0 for u in out)
                out.append(v)
    return out


def events(words, depth):
    """All acceptance sets of depth at most depth, as masks on symbols."""
    full = (1 << len(words)) - 1
    masks = [sum(((w >> i) & 1) << j for j, w in enumerate(words))
             for i in range(max(words).bit_length())]
    ans = {0, full}
    for _ in range(depth):
        ans |= {(left & ~b) | (right & b)
                for b in masks for left in ans for right in ans}
    return ans


def check(m, mode, n=5):
    # Group elements are residues, not the bits of a biased signed integer.
    words = [((i + m//2) % m if mode == "signed" else i) for i in range(m)]
    assert sorted(words) == list(range(m))
    if mode == "signed":
        assert m % 2 and all((w-m//2) % m == z for z, w in enumerate(words))
        exact = sum(a+b+c == 0 for a,b,c in product(range(-m//2+1, m//2+1), repeat=3))
        assert exact < m*m  # wraparound gives extra modular solutions
    else:
        assert m & (m-1) == 0
    k = comb(n-1, 2)
    count = m**(n-1)
    profiles = Counter()
    for xs in product(range(m), repeat=n-1):
        target = [0]*m
        for x, y in combinations(xs, 2):
            target[x ^ y if mode == "xor" else (-x-y) % m] += 1
        profiles[tuple(target)] += 1
    assert sum(profiles.values()) == count
    for d in [0, 1, 2]:
        U = basis(words, d)
        E = events(words, d)
        B = sum(comb(max(words).bit_length(), j) for j in range(d+1))
        assert len(U) <= B and U[0] == [1]*m
        sets = [tuple(i for i in range(m) if mask >> i & 1) for mask in E]
        # Check that every adaptive indicator lies in the monomial span.
        for S in sets:
            assert sum(Q(sum(u[i] for i in S)**2, dot(u,u)) for u in U) == len(S)
        den = lcm(*(dot(u, u) for u in U))
        energy = peak = 0
        for hits, multiplicity in profiles.items():
            # Common denominator k^2 * den for the squared norm of the
            # empirical discrepancy against the normalized basis.
            sc = sum(m * dot(hits, u)**2 * (den // dot(u,u)) for u in U[1:])
            # Select the best test *after* seeing every other word.
            best = max(abs(m*sum(hits[i] for i in S) - k*len(S)) for S in sets)
            assert 4*best**2 * den <= m**2 * sc
            peak += multiplicity*best
            energy += multiplicity*sc
        exact_energy = Q(energy, count*k*k*den)
        avg_peak = Q(peak, count*m*k)
        assert exact_energy == Q(len(U)-1, k)
        assert 4 * avg_peak**2 <= exact_energy
        print(f"{mode} M={m} n={n} assignments={count} depth={d} "
              f"tests={len(E)} rank={len(U)} mean_energy={exact_energy} "
              f"mean_best_discrepancy={avg_peak}")


for order, law in [(5, "signed"), (7, "signed"), (8, "cyclic"), (8, "xor")]:
    check(order, law)

for rho in range(4,65):
    assert 4*rho <= 2**(2*rho)
    assert (4*rho+1)**(2*rho) < 2 * (4*rho)**(2*rho)
print("Checked the dimension estimates at integer coefficients 4 through 64.")
