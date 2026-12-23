"""Note 196, equation (8). Exact arithmetic for uniform rotations."""

if not __debug__:
    raise RuntimeError("Run this check without Python optimization.")


from fractions import Fraction
from itertools import permutations
from math import comb


def fixed_tuple_counts(n, length):
    """Number of distinct ordered tuples fixed by each rotation."""
    return [
        sum(all((v + r) % n == v for v in x)
            for x in permutations(range(n), length))
        for r in range(n)
    ]


def main():
    for n in (4, 5, 8, 16, 32):
        t, k = 1, 2
        assert 2 * t <= n and 1 <= k <= n and k > t and 2 * k <= n
        # Independent rotations r and s have difference uniform on rotations.
        # This confirms the symmetrization premise for positive definiteness.
        counts = [0] * n
        for r in range(n):
            for s in range(n):
                counts[(s - r) % n] += 1
        assert counts == [n] * n
        one = fixed_tuple_counts(n, 1)
        two = fixed_tuple_counts(n, 2)
        assert one == [n] + [0] * (n - 1)
        assert two == [n * (n - 1)] + [0] * (n - 1)
        trace1, trace2 = Fraction(sum(one), n), Fraction(sum(two), n)
        # Solve the two triangular equations in the paper's equation (7).
        b1 = trace1 - 1
        b2 = trace2 - 1 - 2 * b1
        assert trace1 <= 2 and b1 == 0 and b2 == n - 2
        factor = comb(t, k)
        assert factor == 0 and factor * b2 <= 1
        assert b2 > 0  # 1 / 0 is zero with Lean's real-number convention.
        print(f"n={n}, T1={trace1}, T2={trace2}, b1={b1}, b2={b2}, "
              f"C(1,2)*b2={factor * b2}, denominator={factor}")


if __name__ == "__main__":
    main()
