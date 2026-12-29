from math import isqrt

if not __debug__:
    raise SystemExit("Use Python without -O")

for n in (1, 2):
    bound = n**5 * (8 * n**8)
    q = 4 * bound + 3
    while any(q % divisor == 0 for divisor in range(2, isqrt(q) + 1)):
        q += 1
    greatest_zero, least_one = 0, q
    for r in range(-bound, bound + 1):
        for bit in (0, 1):
            residue = (q // 2 * bit - r) % q
            distance = min(residue, q - residue)
            assert int(4 * distance > q) == bit
            if bit:
                least_one = min(least_one, distance)
            else:
                greatest_zero = max(greatest_zero, distance)
    assert greatest_zero == bound and least_one == q // 2 - bound
    print(f"n={n} Q={q} cases={2 * (2*bound + 1)} max zero={greatest_zero} min one={least_one}")
