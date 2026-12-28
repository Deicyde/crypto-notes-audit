"""Exact finite checks for the deterministic Note 146 reduction."""
from itertools import combinations, product
from fractions import Fraction

if not __debug__:
    raise RuntimeError("Run without optimization.")


def prefixes():
    seen = 0
    for size in range(1, 129):
        for q in range(1, 129):
            w = (size + q - 1) // q
            bins = [i // w for i in range(size)]
            assert max(bins) < q
            for k in range(size + 1):
                count = k - (k // w) * w
                assert 0 <= count and count * q < size
                if size <= 32:
                    assert sum((i < k) != (b < k // w)
                               for i, b in enumerate(bins)) == count
                seen += 1
    print(seen, "prefix size, bucket count and cutoff triples")


def partitions(n):
    if n == 0:
        yield ()
        return
    for cells in partitions(n-1):
        yield cells + ((n-1,),)
        for i, cell in enumerate(cells):
            yield cells[:i] + (cell + (n-1,),) + cells[i+1:]


def columns():
    for n in range(1, 4):
        N = 2**n
        H = [[(-1)**((x & y).bit_count()) for y in range(N)] for x in range(N)]
        count = tight = 0
        for cells in partitions(N):
            # Maximizing signs can be chosen independently per row and cell.
            totals = [sum(row[y] for y in c) for row in H for c in cells]
            assert sum(t*t for t in totals) == N*N
            lhs = sum(map(abs, totals))**2
            rhs = len(cells) * N**3
            assert lhs <= rhs
            count += 1
            tight += lhs == rhs
        print(f"N={N}: all {count} partitions, {tight} attaining equality")


def det(a):
    if not a:
        return 1
    return sum(((-1)**j)*v*det([r[:j]+r[j+1:] for r in a[1:]])
               for j, v in enumerate(a[0]) if v)


def basis(M):
    # A nonsingular minor of maximum order fixes independent columns.
    for k in range(len(M), 0, -1):
        for cols in combinations(range(len(M[0])), k):
            rows = [tuple(row[c] for c in cols) for row in M]
            if any(det([rows[i] for i in ix]) for ix in combinations(range(len(M)), k)):
                return rows
    raise ArithmeticError("unexpected zero matrix")


def fit(A, signs):
    dim = len(A[0])
    # Solve all possible sets of tight inequalities until one is feasible.
    for ix in combinations(range(len(A)), dim):
        T = [A[i] for i in ix]
        den = det(T)
        if not den:
            continue
        v = [det([A[i][:j]+(signs[i],)+A[i][j+1:] for i in ix])
             * (1 if den > 0 else -1) for j in range(dim)]
        values = [sum(a*b for a, b in zip(row, v)) for row in A]
        if all(x*y >= abs(den) for x, y in zip(values, signs)):
            return v, values
    return None


def weights():
    # Two arbitrary hidden bit matrices on two rows and two columns.
    # This even includes bit matrices that cannot come from one comparison.
    bit = list(product((0, 1), repeat=4))
    pairs = list(product(range(2), repeat=2))
    ok = failed = 0
    max_weight = 0
    for f, g in product(bit, repeat=2):
        M = [(1-x, x, y-1, -y, f[i], g[i]) for i, (x, y) in enumerate(pairs)]
        A = basis(M)
        for signs in product((-1, 1), repeat=4):
            fit_result = fit(A, signs)
            # The only direction missing from additive matrices is the alternating
            # sum. The same characterization independently decides feasibility.
            def alt(v):
                return v[0] - v[1] - v[2] + v[3]
            feasible = bool(alt(f) or alt(g) or abs(alt(signs)) < 4)
            assert (fit_result is not None) == feasible
            if feasible:
                v, values = fit_result
                assert max(map(abs, v)) <= (2*2+3)**3
                assert max(map(abs, values)) <= (2*2+3)**4
                assert all(a*b >= 1 for a, b in zip(signs, values))
                max_weight = max(max_weight, *map(abs, v))
                ok += 1
            else:
                failed += 1
    print(f"Integer margins: {ok} feasible and {failed} infeasible sign tables, largest coefficient {max_weight}")


def nine_bits():
    # One hidden comparator, followed by an identity threshold.
    N = 512
    alpha = Fraction(623, 65536)
    q = -(-4 // alpha)
    w = (N+q-1) // q
    assert (q, w) == (421, 2)
    order = sorted(range(N), key=lambda y: -y.bit_count())
    assert order[0] == 511
    before = after = changed = 0
    for x in range(N):
        k = sum(x.bit_count()+y.bit_count() >= 10 for y in order)
        for i, y in enumerate(order):
            f = x.bit_count()+y.bit_count() >= 10
            g = i // w < k // w
            goal = (x & y).bit_count() % 2
            if (x, y) == (1, 511):
                assert k == 1 and f and not g and goal == 1
            before += f == goal
            after += g == goal
            changed += f != g
    assert Fraction(before, N*N) == Fraction(1, 2)+alpha
    assert Fraction(after, N*N) >= Fraction(1, 2)+alpha/2
    assert changed*q <= N*N
    print(f"Nine bits: {before} correct before, {after} after, {changed} changed out of {N*N}")
    print(f"q={q}, width={w}, a correct answer is lost at x=1, y=511")


if __name__ == "__main__":
    nine_bits()
    prefixes()
    columns()
    weights()
