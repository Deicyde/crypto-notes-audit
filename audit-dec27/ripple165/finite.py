"""Check carry counts and boundary decisions independently with integer arithmetic."""


def elapsed(k):
    # Count changed bits in each increment, including the last carry.
    flips = sum((n ^ ((n + 1) % (1 << k))).bit_count() for n in range(1 << k))
    return 6 + 7 * flips


def by_words(t, k, capacity):
    assert 14 < capacity and t < capacity and k < capacity
    q = (t // 14 + (t % 14 > 5)) % capacity
    return (q >> k) > 0


assert __debug__, "Run Python with assertions enabled"
times = [elapsed(k) for k in range(18)]
assert times == [14 * 2**k - 8 for k in range(18)]
print("First acceptance, k = 0 through 17:", *times)
trials = 0
wrapped = 0
for n in range(2, 65):
    for d in range(2, 9):
        cap = 1 << (d * n.bit_length())
        assert n + n**d + 3 < cap
        for k in range(n):
            threshold = 14 * 2**k - 8
            for t in sorted({n, n**d, threshold - 1, threshold, threshold + 1}):
                if n <= t <= n**d:
                    assert by_words(t, k, cap) == (threshold <= t)
                    wrapped += t + 8 >= cap
                    trials += 1
print("Admissible boundary tests:", trials)
print("Of these, t + 8 would overflow in:", wrapped)
print("At n = 3, d = 2, k = 0, t = 9 the correct decision is yes.")
assert by_words(9, 0, 16) and (9 + 8) % 16 // 14 == 0
