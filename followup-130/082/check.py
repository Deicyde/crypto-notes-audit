"""Check finite offset conversion in both directions."""
from itertools import product

for modulus in range(1, 17):
    count = 0
    for names in product(range(modulus), repeat=4):
        row = names[0]
        three = tuple((a-row) % modulus for a in names[1:])
        four = (0,) + three
        assert tuple((row+d) % modulus for d in four) == names
        count += 1
    assert count == modulus**4
print(f"Checked {sum(m**4 for m in range(1, 17))} name tuples for moduli 1 to 16.")
for n in range(1, 13):
    for h in range(9):
        spare = 2**n // (n * 4**h * (h+1))
        assert 2**n + (h+1)*spare <= 2**(n+1)
print("Largest allowed name fits n+1 bits for 108 parameter pairs.")
