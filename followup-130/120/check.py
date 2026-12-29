"""Count the gap between four- and three-size windows on five parties."""
from collections import Counter

n = 5
# Subsets of parties are bit masks. A second mask represents a family of subsets.
full = (1 << n) - 1
up = {x: sum(1 << y for y in range(1, full + 1) if y & x == x)
      for x in range(1, full + 1)}


def families(x=full, authorized=0):
    # All strict supersets have already been decided. Never authorize the empty set.
    if x == 0:
        yield authorized
        return
    yield from families(x - 1, authorized)
    proper = up[x] ^ (1 << x)
    if authorized & proper == proper:
        yield from families(x - 1, authorized | (1 << x))


def in_window(family, a, b):
    return all((x.bit_count() >= a or not (family >> x & 1)) and
               (x.bit_count() <= b or family >> x & 1)
               for x in range(full + 1))


counts = Counter()
exceptions = set()
for family in families():
    counts['total'] += 1
    four = in_window(family, 1, 4)
    three = in_window(family, 1, 3) or in_window(family, 2, 4)
    assert not three or four
    counts['four'] += int(four)
    counts['three'] += int(three)
    if four and not three:
        exceptions.add(family)
assert exceptions == {up[1 << i] for i in range(n)}
assert counts == {'total': 7580, 'four': 7579, 'three': 7574}
print(f"n = {n}, total = {counts['total']}, four sizes = {counts['four']}, "
      f"either three-size window = {counts['three']}, difference = {len(exceptions)}")
