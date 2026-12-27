"""Exact three-bit stress test of the shared winning chain. No random draws."""
from fractions import Fraction
from itertools import product

if not __debug__:
    raise RuntimeError("Run this check with assertions enabled.")

cube = range(8)
sub = [[w for w in cube if w & ~u == 0] for u in cube]
pop = int.bit_count


def cylinder(a, r):
    rows = {x & ~r for x in cube if (a >> x) & 1}
    return sum(1 << x for x in cube if x & ~r in rows)


cyl = [[cylinder(a, r) for r in cube] for a in range(256)]


def tables():
    for pattern in range(1, 256, 2):
        values = [(pattern >> x) & 1 for x in cube]
        coeff = [sum((-1)**pop(w ^ y) * values[y] for y in sub[w]) for w in cube]
        terms = [t for t in cube if coeff[t]]
        deriv = []
        for w in cube:
            # Signed differences on every assignment, taken directly from the table.
            a = sum(1 << x for x in cube if sum(
                (-1)**pop(w ^ y) * values[(x & ~w) | y] for y in sub[w]))
            degree = max((pop(t ^ w) for t in terms if not w & ~t), default=-1)
            deriv.append((a, degree))
        yield pattern, terms, deriv


def geometry(lives, k):
    end = max(lives) + 1
    alive = [sum(1 << i for i, life in enumerate(lives) if life >= b)
             for b in range(end + 1)]
    # Include the first empty survivor set. All later time charges increase.
    rows = [{w: min(pop(w & alive[c]) + k*(c-1) for c in range(b+1, end+1))
             for w in sub[alive[b+1]]} for b in range(end)]
    dur = [min(pop(t & alive[c]) + k*(c-1) for c in range(1, end+1)) for t in cube]
    return alive, rows, dur


def chain(g, deriv, k, D):
    alive, rows, _ = g
    ans = []
    for b, row in enumerate(rows):
        chosen = [w for w, top in row.items() if top >= D]
        a = 0
        for w in chosen:
            supp, degree = deriv[w]
            assert degree < 2*k*b + k
            a |= supp
        assert a
        if b:
            peak = max(top for w, top in row.items() if deriv[w][0])
            assert peak-2*k*b < D <= peak
            assert max(0, peak-k*b) < max(0, D-k*b)+2*k*b
            free = alive[b] ^ alive[b+1]
            extended = cyl[a][free]
            assert not ans[-1][0] & ~extended
            ratio = Fraction(pop(extended), pop(a))
        else:
            assert pop(a) * (1 << (k-1)) >= 8
            ratio = Fraction(1)
        ans.append((a, ratio))
    return ans


def run():
    cases = list(tables())
    total = small = marked = chains = folded = nontrivial = 0
    for lives in product(range(5), repeat=3):
        for k in (1, 2):
            original = geometry(lives, k)
            u, _, r = original
            for h in (1, 2, 3):
                clipped = geometry(tuple(min(life, h) for life in lives), k)
                for a, terms, deriv in cases:
                    total += 1
                    if max(map(pop, terms)) < k:
                        assert pop(a) * (1 << (k-1)) >= 8
                        small += 1
                        continue
                    score = max(pop(t)+r[t] for t in terms)
                    guesses = {r[t] for t in terms
                               if pop(t)+r[t] == score and pop(t) < r[t]+k}
                    if not guesses or any(r[t] > k*h for t in terms):
                        marked += 1
                        continue
                    assert all(r[t] == clipped[2][t] for t in terms)
                    for D in guesses:
                        chains += 1
                        left = chain(original, deriv, k, D)
                        right = chain(clipped, deriv, k, D)
                        assert left[:h] == right[:h]
                        assert right[-1][0] == a
                        if h >= len(left):
                            assert left == right
                            continue
                        folded += 1
                        assert len(right) == h+1
                        tail = Fraction(1)
                        for b in range(h, len(left)):
                            assert left[b][0] == cyl[a][u[b+1]]
                            tail *= left[b][1]
                        assert tail == right[h][1] == Fraction(pop(cyl[a][u[h]]), pop(a))
                        nontrivial += tail > 1 and len(left) > h+1
    assert nontrivial > 0
    print(f"local cases {total}, small degree {small}, discarded {marked}")
    print(f"winning guesses checked {chains}, terminal products {folded}")
    print(f"multi-step terminal products strictly above one {nontrivial}")


run()
