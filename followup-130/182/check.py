"""Check the three open pieces on rational grids, especially the vertical line x=1."""

if not __debug__:
    raise RuntimeError("Run without -O")
count = 0
for den in range(1, 65):
    for x in range(-den, 3 * den + 1):
        for y in range(-den, den + 1):
            union = x > 0 and (x < den or x + y > den or x - y > den)
            punctured = x > 0 and (x, y) != (den, 0)
            assert union == punctured
            count += 1
print("Grid comparisons with denominators 1 through 64:", count)
