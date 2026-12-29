"""Test the two framing identities, including empty strings."""
from itertools import product

def strings(n):
    return product(range(2), repeat=n)


count = 0
for k,n in product(range(5),repeat=2):
    for key,message,coins in product(strings(k), strings(n), strings(k)):
        packed = message + coins
        assert packed[:n] == message and packed[n:] == coins
        # A mock ciphertext of variable length, used only to test framing.
        ciphertext = packed + (0,)*sum(coins)
        seen = key + ciphertext
        assert seen[:k] == key and seen[k:] == ciphertext
        count += 1
print(f"Verified two independent framing identities for {count} string triples.")
