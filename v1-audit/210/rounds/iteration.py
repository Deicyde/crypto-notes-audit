"""Check the two objectives in Theorem 1.3 with exact scalar ranks."""
from fractions import Fraction
from itertools import product


def errors(f, g):
    return sum(a != b for a, b in zip(f, g))


def violations(f):
    p = len(f)
    return sum((f[x] + f[y] - f[(x+y) % p]) % p != 0
               for x, y in product(range(p), repeat=2))


def odd_part(f):
    p = len(f)
    return tuple((f[x] - f[-x]) * ((p+1)//2) % p for x in range(p))


def linear(p, a):
    return tuple(a*x % p for x in range(p))


def scalar_test(p):
    tables = list(product(range(p), repeat=p))
    odd = [g for g in tables if all((g[x] + g[-x]) % p == 0 for x in range(p))]
    assert len(odd) == p**((p-1)//2)
    lines = [linear(p, a) for a in range(p)]
    assert set(lines) == {g for g in odd if violations(g) == 0}
    candidates = {}
    for s in odd:
        best = min(errors(s, g) for g in lines)
        nearest = [a for a, g in enumerate(lines) if errors(s, g) == best]
        for weight in (4000000, 4500000):
            # Multiply the entire objective by p^2 before comparing.
            cost = {g: p * errors(s, g) + weight * violations(g) for g in odd}
            assert min(cost.values()) == p * best
            assert {g for g in odd if cost[g] == p * best} == {lines[a] for a in nearest}
        candidates[s] = nearest
    worst, strict = Fraction(0), Fraction(0)
    for f in tables:
        s = odd_part(f)
        optimum = min(errors(f, g) for g in lines)
        for a in candidates[s]:
            gap = errors(f, lines[a])
            assert gap <= 4*optimum
            if optimum:
                ratio = Fraction(gap, optimum)
                worst = max(ratio, worst)
                if len(candidates[s]) == 1:
                    strict = max(ratio, strict)
    print(f"p={p}: {len(tables)} maps, {len(odd)} odd candidates per objective, "
          f"largest ratio {worst}, largest with unique fit to odd part {strict}")
    if p == 5:
        f = (0, 2, 0, 0, 0)
        s = odd_part(f)
        assert s == (0, 1, 0, 0, 4) and candidates[s] == [0, 1] and worst == 4
        for name, h in [('input', f), ('odd part', s)]:
            print(f"{name} {h}: {violations(h)}/{p*p} violations, "
                  f"error counts by slope {[errors(h, g) for g in lines]}")


def unique_family(p):
    assert p >= 7 and all(p % j for j in range(2, p))
    h = (p-1)//2
    k = h//2 + 1
    f = tuple(2*x % p if 1 <= x <= k else 0 for x in range(p))
    s = odd_part(f)
    errors_f = [errors(f, linear(p, a)) for a in range(p)]
    errors_s = [errors(s, linear(p, a)) for a in range(p)]
    assert errors_f[:3] == [k, 2*h, 2*h-k] and set(errors_f[3:]) == {2*h}
    assert errors_s[:2] == [2*k, 2*h-2*k] and set(errors_s[2:]) == {2*h}
    assert errors_f[0] < min(errors_f[1:]) and errors_s[1] < min(errors_s[:1]+errors_s[2:])
    print(f"p={p}, affected pairs={k}/{h}, unique slopes 0 and 1, "
          f"ratio={Fraction(errors_f[1], errors_f[0])}")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    for p in (3, 5):
        scalar_test(p)
    for p in (7, 11, 13, 101, 1009):
        unique_family(p)
