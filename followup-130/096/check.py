"""Compare two honest sampling conventions for polynomials over F5."""
from collections import Counter
from itertools import product

p = 5
checks = 0
for t in range(1, p):
    for secret in range(p):
        def shared(coefficients):
            return tuple(sum(a*x**j for j,a in enumerate(coefficients)) % p
                         for x in range(1, p))

        direct = Counter(shared((secret,) + rest) for rest in product(range(p), repeat=t-1))
        conditioned = Counter(shared(poly) for poly in product(range(p), repeat=t)
                              if poly[0] == secret)
        assert direct == conditioned
        assert sum(direct.values()) == p**(t-1)
        checks += 1
print(f"Matched the full distributions for {checks} threshold and constant pairs.")
