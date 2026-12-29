"""Compare direction flags using a two-round permutation and its inverse."""
from itertools import product

pairs = list(product(range(3), repeat=2))
functions = list(product(range(3), repeat=3))
count = 0
for f, g in product(functions, repeat=2):
    # Note 109's shared permutation on two rounds, inverted by table lookup.
    permutation = {}
    for x, y in pairs:
        z = (x + f[y]) % 3
        permutation[x, y] = z, (y + g[z]) % 3
    inverse = {value:key for key, value in permutation.items()}
    assert len(inverse) == len(pairs)
    for back, pair in product([False,True], pairs):
        # Note 104 takes the complementary direction flag.
        forward = not back
        a, b = pair
        if forward:
            for u in (f, g):
                a, b = b, (a + u[b]) % 3
        else:
            for u in (g, f):
                a, b = (b - u[a]) % 3, a
        assert (a, b) == (inverse if back else permutation)[pair]
        count += 1
print(f"Matched both directions across the two conventions in {count} cases.")
