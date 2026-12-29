"""Check the recurrence and the two folds over a three-element additive group."""
from itertools import product


def forward(rounds, pair):
    x, y = pair
    for f in rounds:
        x, y = y, (x + f[y]) % 3
    return x, y


def backward(rounds, pair):
    y, z = pair
    for f in reversed(rounds):
        y, z = (z - f[y]) % 3, y
    return y, z


functions = list(product(range(3), repeat=3))
total = 0
for r in range(3):
    for rounds in product(functions, repeat=r):
        for pair in product(range(3), repeat=2):
            seq = list(pair)
            for i in range(1, r+1):
                seq.append((seq[i-1] + rounds[i-1][seq[i]]) % 3)
            out = forward(rounds, pair)
            assert out == (seq[r], seq[r+1]) and backward(rounds, out) == pair
            total += 1
print(f"Verified recurrence and round trip in {total} cases for zero to two rounds.")
