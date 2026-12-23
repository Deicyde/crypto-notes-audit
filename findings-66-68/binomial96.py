"""Independent million-bit certificate for the symmetric case of Note 207.

Only integers are used. Run with Python 3 without -O so the assertions execute.
See Winners.md for the proof that every optimizer appears in the search.
"""
from itertools import product
from math import comb

N = 1_000_000
BITS = 22_240
SCALE = 1 << BITS


def square(x):
    """Lower estimates for the sum of two independent copies, modulo 96."""
    z = [0] * 96
    for i, u in enumerate(x):
        z[2*i % 96] += u*u
        for j in range(i):
            z[(i+j) % 96] += 2*u*x[j]
    return [a >> BITS for a in z]


def bins(n):
    """Each entry underestimates SCALE * Pr(weight = r mod 96)."""
    x = [SCALE] + [0]*95
    for digit in bin(n)[2:]:
        x = square(x)
        if digit == '1':
            x = [(a+b)//2 for a, b in zip(x, x[-1:] + x[:-1])]
    return x


def vectors(x):
    """Class vectors in the real basis (1, omega), scaled by SCALE."""
    for r in range(32):
        z = [0, 0, 0]
        for j in (r, r+32, r+64):
            z[j % 3] = x[j]
        yield z[0]-z[2], z[1]-z[2]


def norm2(a, b):
    return a*a - a*b + b*b


def candidates(m, err):
    # Replace unresolved determinant signs by all assignments, including
    # the index i itself. The two orientations require both global signs.
    tolerance = 4*SCALE*err + 2*err**2
    unresolved = set()
    tables = set()
    for i, (a, b) in enumerate(m):
        assert norm2(a, b) > err**2  # The exact class vector is nonzero.
        signs = []
        for j, (c, d) in enumerate(m):
            det = a*d - b*c
            if abs(det) <= tolerance:
                signs.append(0)
                if i < j:
                    unresolved.add((i, j))
            else:
                signs.append(1 if det > 0 else -1)
        tied = [j for j, t in enumerate(signs) if t == 0]
        assert i in tied
        for choices in product((1, -1), repeat=len(tied)):
            for j, h in zip(tied, choices):
                signs[j] = h
            tables.add(tuple(signs))
            tables.add(tuple(-v for v in signs))
    return tables, sorted(unresolved)


def score(t, m):
    a, b = (sum(g*u for g, u in zip(t, v)) for v in zip(*m))
    return norm2(a, b)


def wave(s):
    return tuple(1 if (s-11*r) % 32 < 16 else -1 for r in range(32))


def degree(t):
    # Inverse binomial transform over F_2 at weights 0..31. As t depends
    # only on the residue, it has a multilinear representative of degree <32.
    bits = [(1-s)//2 for s in t]
    return max((j for j in range(32)
                if sum(comb(j, r)*bits[r] for r in range(j+1)) % 2), default=0)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to keep certificate checks enabled.")
    # Independent direct small binomial test, including residues that wrap.
    for n in (0, 1, 96, 175):
        reference = [0] * 96
        for w in range(n+1):
            reference[w % 96] += comb(n, w) << (BITS-n)
        assert bins(n) == reference

    x = bins(N)
    err = SCALE - sum(x)
    assert 0 <= err < SCALE
    print(f'n={N}, precision={BITS} bits, missing probability mass={err}/2^{BITS}')
    m = list(vectors(x))
    tables, ties = candidates(m, err)
    assert ties == [(0, 16)] and len(tables) == 66
    print('Unresolved off-diagonal determinants:', ties)
    print('Candidate sign tables covering all optimizers:', len(tables))

    shifts = {wave(s): s for s in range(32)}
    assert len(shifts) == 32 and shifts.keys() <= tables
    scored = sorted(((score(t, m), t) for t in tables), reverse=True)
    best = sorted(shifts[t] for _, t in scored[:4])
    assert best == [2, 13, 18, 29]
    gap = scored[3][0] - scored[4][0]
    pair_error = 4*SCALE*err
    assert pair_error < 1 << (2*BITS-22226)
    assert gap - pair_error > 1 << (2*BITS-20178)
    print('Pairwise squared-correlation error < 2^-22226')
    print('Certified fourth-to-fifth squared-correlation gap among candidates > 2^-20178')

    # Input complementation w -> N-w reflects residues. Global sign and
    # reflected negation generate all four winners from shift 2.
    t = wave(2)
    reflected = tuple(t[(N-r) % 32] for r in range(32))
    orbit = {tuple(g*v for v in row) for row in (t, reflected) for g in (1, -1)}
    assert orbit == {wave(s) for s in best}
    assert all(degree(u) == 16 for u in orbit)
    print('Four tied winning shifts:', best)
    print('Every winning Boolean function has degree 16.')


if __name__ == '__main__':
    main()
