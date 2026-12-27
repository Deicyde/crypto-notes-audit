"""Check a small table exhaustively and test the large integer budgets.

The small table is a sampler example, not an instance of the PCP.
The large tests use synthetic parameters within the arithmetic bounds.
"""
from collections import Counter
from itertools import chain
from math import prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def toy():
    X, h, D = 4, 3, 12

    def rows(i, b):
        return [(i, j, x, tuple((x + j * u + i * u) % X for u in range(11)))
                for j in range(b) for x in range(X)]

    idle = rows(0, 1)
    active = [rows(1, 1), rows(2, 2)]
    widths = [len(part) // X for part in active]
    old = idle * D + list(chain.from_iterable(
        part * (D // b) for part, b in zip(active, widths)))
    N = len(old)
    P = 1 << N.bit_length()
    assert P % X == N % X == 0
    a = (P-N) // X
    assert a >= h*h*max(widths)
    extra = list(chain.from_iterable(
        part * (a // h // b + 1) for part, b in zip(active, widths)))
    z, rem = divmod(P-N-len(extra), X)
    assert z > 0 and rem == 0
    extra += idle * z
    # The first N words keep all original indices, including duplicates.
    pick = list(range(N)) + [old.index(row) for row in extra]
    new = [old[i] for i in pick]
    assert len(pick) == P and set(pick) == set(range(N))
    for table in (old, new):
        for slot in range(11):
            assert Counter(row[3][slot] for row in table) == {
                x: len(table)//X for x in range(X)}
    rows_to_test = list(chain.from_iterable(active))
    oldmass, newmass = Counter(old), Counter(new)
    count = 1 << len(rows_to_test)
    for mask in range(count):
        bad = [row for j, row in enumerate(rows_to_test) if mask >> j & 1]
        r, s = sum(map(oldmass.get, bad)), sum(map(newmass.get, bad))
        assert (s == 0) == (r == 0)
        assert s * N >= r * (P+X)
    print(f"Toy example. N={N}, P={P}, X={X}, {z} extra idle lists")
    print(f"All {N} old indices retained, 11 uniform slots, {count} rejection patterns verified")


def budgets(j, s, b, L):
    ell, q = 2**j, 4**j
    X, h = q**(6*b), 8*(q-1)
    assert j >= 23 and 1 <= s <= b and s <= L <= ell**5*s
    A = prod(q-i for i in range(1, 11))
    widths = [X]*3 + [q**(3*b), q-1] + [(L*q)**3*A]*2 + [1]
    N = 8 * prod(X*w for w in widths)
    P = 1 << N.bit_length()
    a, rem = divmod(P-N, X)
    B = max(widths)
    assert not rem and P % (8*X**8) == N % (8*X**8) == 0
    assert h*h*B <= 8*X**7 <= a and B <= X**6
    # Compress identical sizes. Omit exactly the scalar-one component.
    multiplicities = Counter()
    for i, w in enumerate(widths):
        if i != 4:
            multiplicities[w] += q-1
    multiplicities[1] += q-2
    assert sum(multiplicities.values()) == h-1
    D = N // (h*X)
    assert N == D*h*X
    z = a
    for w, copies in multiplicities.items():
        assert D % w == 0
        u = (a // h // w + 1)*w
        z -= u*copies
        assert 1 <= h*u - a <= h*B
        # Compare old versus retained plus surplus multiplicity per row.
        assert (D//w + u//w)*N >= (D//w)*(P+X)
    assert z >= B
    print(f"j={j}, s={s}, b={b}, L={L}, full coin count={P.bit_length()-1}, "
          f"bit length of idle copies={z.bit_length()}")


if __name__ == "__main__":
    toy()
    print("Synthetic dimensions. No claim that the curve construction selects these values.")
    for j in (23, 24, 31):
        for s, b in ((1, 1), (2, 3), (8, 12)):
            for L in (s, (2**j)**5*s):
                budgets(j, s, b, L)
    print("All 18 budget tests passed.")
