"""Exact tests of sign-conditional product bounds. Standard library only."""
from itertools import permutations
from fractions import Fraction


def parity(h):
    return sum(x > y for i, x in enumerate(h) for y in h[i+1:]) % 2


def back(h, g):
    return tuple(h.index(k) for k in g)  # h^{-1} g


def weights(total, slots):
    if slots == 1:
        yield (total,)
    else:
        for k in range(total + 1):
            for w in weights(total - k, slots - 1):
                yield (k,) + w


def small(D):
    G = list(permutations(range(3)))
    N = len(G) // 2
    s = list(map(parity, G))
    idx = [[G.index(back(h, g)) for h in G] for g in G]
    laws = []
    for w in weights(D, len(G)):
        odd = sum(a*b for a, b in zip(w, s))
        masses = (D - odd, odd)
        err = max(abs(N * a - masses[b]) for a, b in zip(w, s))
        if 2 * err <= D:
            laws.append((w, masses, err))
    tests = zeros = 0
    for x, p, d1 in laws:
        for y, q, d2 in laws:
            d = max(d1, d2)
            prod = [sum(a * y[i] for a, i in zip(x, line)) for line in idx]
            assert sum(prod) == D**2
            for z, b in zip(prod, s):
                c = p[0]*q[b] + p[1]*q[1-b]
                delta = abs(N*z - c)
                assert delta <= 2*d1*d2  # signed residual multiplication
                assert (D-d)*delta <= d*c
                if c and 2*d < D:
                    assert z > 0
                tests += 1
                zeros += int(c > 0 and z == 0)
    print(f"S3 denominator={D} laws={len(laws)} pairs={len(laws)**2} "
          f"targets={tests} occupied-class zeros (only possible at error 1)={zeros}")

    # One deterministic noncommutative word for every starting law.
    words = 0
    for j, (start, _, _) in enumerate(laws):
        z = start
        denom = D
        error = laws[j][2]
        for k in range(2, 26):
            y, _, dy = laws[(j + k*k + 11*k) % len(laws)]
            z = tuple(sum(a*y[i] for a, i in zip(z, line)) for line in idx)
            denom *= D
            error = max(error, dy)
            assert sum(z) == denom
            odd = sum(a*b for a, b in zip(z, s))
            for w, b in zip(z, s):
                c = (denom-odd, odd)[b]
                lhs = abs(N*w-c)
                assert lhs * D**(k-1) <= k*c*(2*error)**(k-1)
                assert (D-error)*lhs <= error*c
        words += 1
    print(f"S3 denominator={D} nonidentical 25-factor words={words}, all prefixes 2..25 checked")


def sharp(n):
    G = list(permutations(range(n)))
    N = len(G) // 2
    g = (1, 0, *range(2, n))
    signs = {h: parity(h) for h in G}
    f = {}
    for b in (0, 1):
        H = [h for h in G if signs[h] == b]
        assert len(H) == N and N % 2 == 0
        f.update({h: 1 if i < N//2 else -1 for i, h in enumerate(H)})
    for D in (2, 3, 16, 10**6):  # d = 1/D
        mu = {h: (1 if signs[h] else D-1) + f[h] for h in G}
        for tau in (-1, 1):
            nu = {back(h, g): (D-1 if signs[h] else 1) + tau*f[h] for h in G}
            for law in (mu, nu):
                assert set(law) == set(G) and min(law.values()) >= 0
                assert sum(law.values()) == N*D
                assert sum(w for h, w in law.items() if signs[h]) == N
                assert sum(w == 0 and signs[h] for h, w in law.items()) == N//2
                assert max(abs(w - (1 if signs[h] else D-1)) for h, w in law.items()) == 1
                score = Fraction(2*N*sum(w*w for w in law.values()), (N*D)**2)
                assert score == Fraction(2*D**2 - 4*D + 8, D**2) <= 2
            z = sum(mu[h]*nu[back(h, g)] for h in G)
            c = 2*(D-1)*N**2
            assert Fraction(N*z-c, c) == Fraction(tau, D-1)
            assert (z == 0) == (D == 2 and tau == -1)
        print(f"S{n} d=1/{D} missing odd per law={N//2}/{N} "
              f"a_n={score} conditional errors=+/-{Fraction(1, D-1)}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    for D in (7, 8):
        small(D)
    for n in (4, 5, 6):
        sharp(n)
