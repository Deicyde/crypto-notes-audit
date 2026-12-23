"""Exact arithmetic checks for the scope of Note 147. Python 3.10+."""
from fractions import Fraction
from itertools import product


def three(bits):
    s = sum(bits)
    return int(s - 2 * (s >= 2) >= 1)


def count_digit_gates(n, d):
    e, q = d - 1, 2
    while q**e <= n:
        q += 2
    assert (q - 2)**e <= n < q**e
    gates = e * (q - 1) + 1
    log_ceil = (n - 1).bit_length()
    # The positive e-th powers of the two sides of Theorem 1.1.
    assert (10**5 * gates)**e * log_ceil**2 > n * e**e
    for s in range(n + 1):
        earlier = 0
        input_weights = n
        for j in reversed(range(e)):
            assert input_weights <= n + q**e
            unit = q**j
            tests = [int(s - earlier >= t * unit) for t in range(1, q)]
            earlier += sum(tests) * unit
            input_weights += (q - 1) * unit
        assert earlier == s
        odd = sum(tests[::2]) - sum(tests[1::2]) >= 1
        assert odd == (s % 2 == 1)
    return q, gates


if __name__ == "__main__":
    table = [three(bits) for bits in product(range(2), repeat=3)]
    assert table == [sum(bits) % 2 for bits in product(range(2), repeat=3)]
    print("Three bits, two gates, outputs in lexical order:", table)
    # B(d)/2 = e/200000 * (3/4)^(1/e). For e<=200000 this is <1.
    # When e=200001, Bernoulli gives (B(d)/2)^e >= the value below.
    assert Fraction(3, 4) * (1 + Fraction(200001, 200000)) > 1
    print("First unrestricted depth cap violating the exact-depth formula: 200002")
    count = 0
    for n in range(3, 129):
        for d in range(2, 11):
            count_digit_gates(n, d)
            count += 1
    print("All Hamming weights checked for", count, "pairs (n,d) with 3<=n<=128 and 2<=d<=10.")
    assert count_digit_gates(999, 4) == (10, 28)
    print("999 bits at depth 4: base 10, 28 gates, all 1000 possible counts checked.")
    lower = Fraction(2 * 2**50, 10**5 * 100)
    assert lower > 10**8
    print("n=2^100, d=3: lower endpoint =", lower)
    for b in (0, 5, 20):
        m = 2**b
        k = (5 + b)**2
        n = 10**5 * m * k
        assert 2**(5 + b) == 32 * m
        assert (n - 1) // (10**5 * m) == k - 1
        print(f"Both subcube inequalities tight at m={m}, k={k}, n={n}")
        if b == 20:
            assert Fraction(n, m**2 + 1) < 60
