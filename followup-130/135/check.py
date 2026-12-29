"""Count leaf positions and distinct prefixes of complete finite trees."""
from itertools import product

count = 0
for arity in range(1, 5):
    for r in range(7):
        leaves = list(product(range(arity), repeat=r))
        assert len(leaves) == arity**r
        levels = [len({v[:j] for v in leaves}) for j in range(r)]
        assert levels == [arity**j for j in range(r)]
        assert all(level <= arity**r for level in levels)
        if (arity, r) == (2, 3):
            print(f"Binary depth 3 has {len(leaves)} leaves and {sum(levels)} internal nodes.")
        count += 1
print(f"Checked {count} arity and depth pairs.")
