"""Check the indices of a sliding window with a toy table."""
from itertools import product

count = 0
for k in range(2,7):
    for initial in product(range(3),repeat=k):
        seq = list(initial)
        current = initial
        for h in range(9):
            assert current == tuple(seq[h:h+k])
            f = lambda t: (h + sum((j+1)*v for j,v in enumerate(t))) % 3
            seq.append((seq[h] + f(seq[h+1:h+k])) % 3)
            nxt = current[1:] + ((current[0] + f(current[1:])) % 3,)
            assert ((nxt[-1]-f(nxt[:-1]))%3,) + nxt[:-1] == current
            current = nxt
            count += 1
        assert current == tuple(seq[-k:])
print(f"Matched {count} successive windows, including reverse round trips.")
