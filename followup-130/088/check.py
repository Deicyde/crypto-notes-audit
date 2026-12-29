"""Recompute the two public string lengths in bits from the row layouts."""
paper = 169_629 * 256 * 8 * 29 * 201
runs = 165_752 * (2**43) // (2**43)
columns = runs * 2**3
formal = columns * 2**8 * 27 * 221
for label, bits in [('paper', paper), ('Lean', formal)]:
    assert bits % 8 == 0 and bits // (8 * 10**9) == 253
    print(f"{label} = {bits} bits = {bits//8} bytes")
assert formal - paper == 8 * 70_334_208
print(f"Difference = {(formal-paper)//8} bytes")
