"""Test the honest branch of the decapsulation interface on tagged messages."""
from itertools import product

count = 0
for width in (1, 2, 3, 4):
    messages = range(width)
    for randomness in product(range(2), repeat=width):
        def encode(m):
            return m, randomness[m]

        for seed, original in product(messages, repeat=2):
            sent = encode(original)
            recovered = sent[0]
            point = (recovered, sent) if encode(recovered) == sent else (seed, sent)
            assert point == (original, sent)
            count += 1
print(f"Matched the sender and receiver input to the final function in {count} honest runs.")
