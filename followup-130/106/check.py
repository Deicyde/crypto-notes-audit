"""Compare the recursive and iterative order on two-bit words."""
from itertools import permutations, product

def recursive(keys, p, x):
    if not p:
        return keys[0] ^ x
    return keys[-1] ^ p[-1][recursive(keys[:-1], p[:-1], x)]


perms = list(permutations(range(4)))
count = 0
for r in range(4):
    for p in product(perms[:4], repeat=r):
        for keys in product(range(4),repeat=r+1):
            for x in range(4):
                y = keys[0] ^ x
                for j in range(r):
                    y = keys[j+1] ^ p[j][y]
                assert recursive(keys,p,x) == y
                count += 1
print(f"Matched the two composition orders in {count} cases.")
