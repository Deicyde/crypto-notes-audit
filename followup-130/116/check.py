"""Compare sending a coordinate to its new position with reading by the inverse."""
from itertools import permutations, product

count = 0
for wiring in permutations(range(4)):
    for v in product(range(2),repeat=4):
        sent = [None]*4
        for p in range(4):
            sent[wiring[p]] = v[p]
        read = [v[wiring.index(q)] for q in range(4)]
        assert sent == read
        assert all(read[wiring[p]] == v[p] for p in range(4))
        count += 1
print(f"Matched the two wiring descriptions for {count} wiring and input pairs.")
