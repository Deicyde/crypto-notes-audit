"""Check all marked input sets on two and three bits using integer weights."""
from fractions import Fraction as Q
from math import lcm


def masks(n):
    # The average of the singleton-error polynomials for a nonempty set S.
    # Check the numerator on the cube and extract its multilinear coefficients.
    N = 2**n
    signs = [(-1)**x.bit_count() for x in range(N)]
    table = {}
    for S in range(1, 1 << N):
        k = S.bit_count()
        vals = [k * int(x != 0) + signs[x] * ((S >> x) & 1) for x in range(N)]
        mask = sum(1 << x for x, v in enumerate(vals) if v != k * int(x != 0))
        assert mask == S
        for bit in range(n):
            for x in range(N):
                if x & (1 << bit):
                    vals[x] -= vals[x ^ (1 << bit)]
        assert vals[-1] == 0
        table[S] = mask
    return table


def test(n):
    N = 2**n
    errors = masks(n)
    cases = queries = 0
    lo, hi = Q(1, N), Q(1, 3)
    for S in errors:
        k = S.bit_count()
        if k < 2:
            continue
        threshold = Q(1, N-k+1)
        probes = {lo, hi, (lo+hi)/2, (3*lo+hi)/4, (lo+3*hi)/4}
        if threshold <= hi:
            probes.add(threshold)
        for e in sorted(probes):
            gap = min(e, (N*e-1)/(k-1))
            room = [e - (gap if S >> x & 1 else 0) for x in range(N)]
            assert sum(room) >= 1-gap > 0
            single = [r*(1-gap)/sum(room) for r in room]
            den = lcm(*(r.denominator for r in single+[gap, e]))
            # Each row is (integer mass, list of outcomes in the atom).
            old = [(int(den*single[x]), [errors[1 << x]]) for x in range(N)]
            new = old.copy()
            old.append((int(den*gap), [errors[1 << x] for x in range(N) if S >> x & 1]))
            new.append((int(den*gap), [errors[S]]))
            assert sum(a for a, _ in old) == sum(a for a, _ in new) == den
            # For an outer probability, an atom counts if any outcome qualifies.
            def summary(rows):
                out = []
                for a, outcomes in rows:
                    bits = 0
                    for mask in outcomes:
                        bits |= mask
                    out.append((a, bits))
                return out
            before, after = summary(old), summary(new)
            assert before == after
            for U in errors:
                old_any = sum(a for a, bits in before if bits & U)
                new_any = sum(a for a, bits in after if bits & U)
                assert old_any == new_any
                if U.bit_count() == 1:
                    assert old_any <= int(den*e)
                else:
                    # Every old outcome misses just one input. All new atoms are singletons.
                    all_old = 0
                    all_new = sum(a for a, bits in after if bits & U == U)
                    assert all_new-all_old == (int(den*gap) if U & S == U else 0)
                    if U == S:
                        assert Q(all_new-all_old, den) == min(e, (N*e-1)/(k-1))
                queries += 1
            if S == 3 and e == hi:
                print(f"n={n} first two inputs, error cap {e}, intersection gap {gap}")
            cases += 1
    print(f"n={n} degree at most {n-1}, {len(errors)} error patterns, {cases} examples, {queries} subset tests")


if __name__ == "__main__":
    test(2)
    test(3)
