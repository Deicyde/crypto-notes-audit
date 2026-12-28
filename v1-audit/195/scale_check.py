"""Note 195. Test affine sheet functions on the first congruence cover.

Use the binary multiplication blocks themselves, with no Frobenius
diagonalization, to compute the rank of the compatibility conditions.
"""
from functools import lru_cache

F = range(64)
basis = range(6)
low = range(17)
high = range(17, 64)


def product(a, b):
    c = 0
    while b:
        if b & 1:
            c ^= a
        b >>= 1
        a <<= 1
        if a & 64:
            a ^= 0b1000011  # x^6 + x + 1
    return c


mult = [bytes([product(a, b) for b in F] + [0]*192) for a in F]
assert all(set(mult[a][:64]) == set(F) for a in range(1, 64))
inverse = [0] + [mult[a].index(1) for a in range(1, 64)]
powers = []
for t in F:
    seq = [1]
    for i in range(64):
        seq.append(mult[t][seq[-1]])
    assert seq[64] == t
    powers.append(seq)


def rank(rows):
    # One byte per field element, low column first.
    pivots = {}
    for v in rows:
        while v:
            p = (v.bit_length()-1)//8
            c = v >> (8*p)
            if p not in pivots:
                pivots[p] = v.to_bytes(p+1, 'little').translate(mult[inverse[c]])
                break
            v ^= int.from_bytes(pivots[p].translate(mult[c]), 'little')
    return len(pivots)


def xor(values):
    v = 0
    for x in values:
        v ^= x
    return v


def multiply(A, B):
    return tuple(tuple(xor(mult[a][b] for a, b in zip(r, c)) for c in zip(*B))
                 for r in A)


def pack(v):
    return int.from_bytes(bytes(v), 'little')


# The ordinary coefficient maps and their extension from F2 to F64.
def blocks(dim):
    if dim == 1:
        return [((t,),) for t in F]
    return [tuple(tuple((mult[t][1 << j] >> i) & 1 for j in basis) for i in basis)
            for t in F]


def test(dim):
    L = blocks(dim)
    # Check every pair of multipliers, and the full interpolation formula
    # for extracting every coefficient of degree at least 17.
    assert all(multiply(L[a], L[b]) == L[mult[a][b]] for a in F for b in F)
    assert all(xor(mult[powers[t][63-r]][powers[t][i]] for t in F) == int(i == r)
               for r in high for i in F)

    @lru_cache(None)
    def moment(u, k):
        # Sum t^u L(t^k). The scalar t^u comes from translation of
        # the sheet coordinate. The L term acts on coefficient slots.
        return tuple(tuple(xor(mult[powers[t][u]][L[powers[t][k]][a][b]]
                               for t in F) for b in range(dim)) for a in range(dim))

    def compatibility():
        for r in high:
            for s in high:
                rows = [0]*dim
                for i in low:
                    A = moment(8, 63-r+i)
                    if not any(map(any, A)):
                        continue
                    for j in low:
                        B = moment(1, 63-s+j)
                        if not any(map(any, B)):
                            continue
                        for k, row in enumerate(multiply(A, B)):
                            rows[k] |= pack(row) << (8*dim*(17*i+j))
                yield from rows

    loss = rank(compatibility())
    nullity = 2*17**2*dim - loss
    print(f"coefficient slots={dim}, compatibility rank={loss}, affine nullity={nullity}")
    return nullity


ordinary = test(1)
expanded = test(6)
assert ordinary == 570
assert expanded == 3252
assert 6*ordinary - expanded == 168
print("six identical copies:", 6*ordinary, "difference:", 6*ordinary-expanded)

# Separate prediction after splitting the multiplication representation.
losses = []
for j in basis:
    u = 2**((3-j) % 6)
    v = 2**((-j) % 6)
    losses.append(sum(i+u >= 17 and k+v >= 17 for i in low for k in low))
print("Frobenius losses:", losses)
assert sum(losses) == 6*2*17**2 - expanded


def reduce_exp(e):
    # As functions on the field. Preserve the distinction between 0 and 63.
    return 1 + (e-1) % 63 if e else 0


def filtration(u, v):
    """Exact nullity for each sheet-degree cutoff, via binary elimination."""
    blocks = {}
    nullities = []
    deficiency = 0
    for k in F:
        shifts = [s for s in range(k+1) if s & k == s]
        for i in low:
            for j in F:
                key = ((i+u*k) % 63, (j+v*k) % 63)
                coords, basis_vectors = blocks.setdefault(key, ({}, {}))
                column = 0
                for s in shifts:
                    x, y, z = reduce_exp(i+u*s), reduce_exp(j+v*s), k-s
                    if y in low:
                        continue
                    assert key == ((x+u*z) % 63, (y+v*z) % 63)
                    column ^= 1 << coords.setdefault((x, y, z), len(coords))
                while column:
                    p = column.bit_length()-1
                    if p not in basis_vectors:
                        basis_vectors[p] = column
                        break
                    column ^= basis_vectors[p]
                if not column:
                    deficiency += 1
        assert deficiency + sum(len(b) for _, b in blocks.values()) == (k+1)*17*64
        nullities.append(deficiency)
    return nullities


profiles = [filtration(2**((3-j) % 6), 2**((-j) % 6)) for j in basis]
assert profiles[:3] == profiles[3:]
assert all(t[0] == 289 and t[1] == 578-loss and t[63] == 12489
           for t, loss in zip(profiles, losses))
sums = list(map(sum, zip(*profiles)))
diff = [6*a-b for a, b in zip(profiles[0], sums)]
print('equal cutoffs:', [i for i, x in enumerate(diff) if not x])
print('largest positive difference:', max(diff), 'at', diff.index(max(diff)))
print('most negative difference:', min(diff), 'at', diff.index(min(diff)))
print('cutoff, first three twists, six identical copies, transported matrix, difference')
for i in sorted({0, 1, 2, 3, 7, 15, 31, 62, 63, diff.index(max(diff)), diff.index(min(diff))}):
    print(i, *(t[i] for t in profiles[:3]), 6*profiles[0][i], sums[i], diff[i])
