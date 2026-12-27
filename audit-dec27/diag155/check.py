"""Exact small tests of the two successive restrictions. No numerical ranks."""
import itertools

if not __debug__:
    raise RuntimeError("Run with asserts enabled")


def subsets(items):
    for i in range(len(items)+1):
        yield from itertools.combinations(items, i)


def rank(columns):
    basis = {}
    for v in columns:
        while v:
            j = v.bit_length()
            if j not in basis:
                basis[j] = v
                break
            v ^= basis[j]
    return len(basis)


def example(h):
    cells = list(itertools.product(range(h), repeat=2))
    P = [(i, h-1-i) for i in range(h)]
    parity = [(i,j) for i,j in cells if (i+j-h+1)%2 == 0]
    variable = [p for p in parity if p not in P]
    D = {j-i for i,j in P}
    # Each bit of a vector describes one setting of the free C entries.
    count = 1 << len(parity)
    full = (1 << count)-1
    X = {e:full for e in cells}
    for bit, e in enumerate(parity):
        X[e] = sum(1 << i for i in range(count) if (i >> bit) & 1)
    matched = 0
    for cols in itertools.permutations(range(h)):
        v = full
        for e in enumerate(cols):
            v &= X[e]
        matched |= v
    leftover = sum(1 for i,j in parity if (i%2 or j%2))
    assert matched.bit_count() == count - ((1 << leftover) if h%2 else 0)

    # Test every individual increasing minor and every competing
    # permutation. Compute the bit vector of each minor modulo two.
    values = {}
    permutations = 0
    for d in range(1-h,h):
        for selected in subsets([(i,j) for i,j in cells if j-i == d]):
            rows = [i for i,_ in selected]
            a = sum((i+j-h+1)**2 for i,j in selected)
            r = 0
            for alt in itertools.permutations(rows):
                b = sum((i+j+d-h+1)**2 for i,j in zip(rows,alt))
                assert a-b == sum((i-j)**2 for i,j in zip(rows,alt))
                assert (a == b) == (tuple(rows) == alt)
                bits = full
                for i,j in zip(rows,alt):
                    bits &= X[i,j+d]
                r ^= bits
                permutations += 1
            values[selected] = r

    groups = 0
    for U in subsets(variable):
        cols = []
        for W in subsets(P):
            v = matched
            for d in D:
                minor = tuple(sorted((i,j) for i,j in U+W if j-i == d))
                v &= values[minor]
            cols.append(v)
        assert rank(cols) == 1 << h
        groups += 1
    # Multiplying by the omitted common factors on the rational cube
    # preserves independence since each is strictly positive there.
    print(f"h={h}: {permutations} minor terms, {matched.bit_count()}/{count} matched rows, "
          f"{groups} groups each of rank {1 << h} after removing common factors")


for size in range(2,6):
    example(size)
