"""Check the truncation and transfer arithmetic using exact integers."""
from fractions import Fraction as F


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    base = 1 - F(3, 64)**2
    assert base == F(4087, 4096)
    n = 2**18
    # Avoid rounding the variance or evaluating its square root.
    a, b = base.numerator**n, base.denominator**n
    assert 3*a * 2**828 < b and a * 2**830 < b

    assert 9 * a * 2**828 < b
    print("The exact branch deviation gives single-label loss below 12 times 2^-414.")

    def labels(r):
        return 3 * 2**r - 2

    def passes(r):
        return (36*labels(r) * 2**160)**2 * a < b

    for r in (242, 247):
        factor = 36*labels(r)
        assert factor * 2**160 < 2**415
        assert passes(r)
        print(f"Label radius {r} passes with branch standard deviation at most 2^-415.")
    assert passes(249) and not passes(250)
    print("Largest radius certified by the exact 36-times-standard-deviation test is 249.")

    # Separate losses for the two same-color events, as in Rule.lean.
    cut = 1 - F("0.4599418") - F("0.4599386")
    bias = max(F(1, 2) - F("0.5000007"), F(1, 2) - F("0.4999976"))
    margin = min((F("0.08012") - cut)/2, F("0.00001") - bias)
    assert margin == F(1, 5_000_000)
    assert F(1, 10**12) < margin
    print(f"Allowed loss per event {margin}, {margin * 10**12} times the Lean allowance.")
    R = n + 241
    assert 2*(R + 17 + 2) <= 525000
    final = F(3, 2)*F("0.08012") + F("0.00001") + F(1, 2**17)
    assert final < F("0.1202")
    print(f"Margin below 0.1202 at the stated size threshold: {F('0.1202') - final}")


if __name__ == "__main__":
    main()
