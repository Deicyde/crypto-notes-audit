"""Two equality cases of the smaller-grid argument. No external packages."""
from itertools import product
from functools import cache

if not __debug__:
    raise RuntimeError("Run without -O.")


def rank(vectors, degree):
    """Packed binary columns for a linear map over an extension of degree 'degree'."""
    pivots = {}
    for v in vectors:
        while v:
            i = v.bit_length()
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    assert len(pivots) % degree == 0
    return len(pivots) // degree


def check(d, modulus, length):
    h = modulus.bit_length()-1
    q = 1 << h

    @cache
    def mul(a, b):
        z = 0
        while b:
            if b & 1:
                z ^= a
            a <<= 1
            if a >= q:
                a ^= modulus
            b >>= 1
        return z

    assert all({mul(a, b) for b in range(q)} == set(range(q)) for a in range(1, q))

    @cache
    def jet(point, exp):
        # Multiply by point[i]+e_i, with e_i^2=0. The mask records the subset of e's.
        v = [1] + [0]*((1 << d)-1)
        for i, n in enumerate(exp):
            for _ in range(n):
                v = [mul(z, point[i]) ^ (v[j ^ (1 << i)] if (j >> i) & 1 else 0)
                     for j, z in enumerate(v)]
        return tuple(v)

    # L has rows p f_j + f_{j+1}, p the product of all d variables.
    # Its first length+1 columns form a chain. Include length free columns.
    n = 2*length + 1
    points = list(product(range(q), repeat=d))
    assert 4*d == q
    for cut in (q-2, q):
        basis = [(j, e, 1 << z) for j in range(n)
                 for e in product(range(cut), repeat=d) for z in range(h)]
        index = {e: k for k, e in enumerate(product(range(cut+1), repeat=d))}
        stride = len(index)
        polys = []
        tabs = []
        for j, e, scalar in basis:
            out = []
            if j < length:
                out.append((j, tuple(x+1 for x in e)))
            if 0 < j <= length:
                out.append((j-1, e))
            polys.append(sum(scalar << (h*(r*stride + index[t])) for r, t in out))
            tabs.append(sum(mul(scalar, jet(a, t)[0]) << (h*(r*len(points)+i))
                            for r, t in out for i, a in enumerate(points)))
        rp, rt = rank(polys, h), rank(tabs, h)
        nullity = n*cut**d - rp
        extra = max(0, cut-length)
        assert nullity == length*cut**d + extra**d
        assert rt == (rp if cut < q else length*q**d)
        assert (rt < rp) == (cut == q)
        shift = length*stride*h
        dims = set()
        for a in points:
            # dim E(ker M) = rank(M,E) - rank(M), by projecting onto M.
            joined = []
            for size in (1, 1 << d):
                def extend(j, e, s):
                    return sum(mul(s, z) << (shift+h*(size*j+i))
                               for i, z in enumerate(jet(a, e)[:size]))
                joined.append(rank((m | extend(*b) for m, b in zip(polys, basis)), h)-rp)
            dims.add(tuple(joined))
        assert dims == {(length + min(extra, 1), (1 << d)*length + min(extra, 2)**d)}
        values, jets = next(iter(dims))
        assert n-2*length <= values and (1 << d)*(n-2*length) <= jets
        print(f"Q={q} d={d} cutoff={cut} rank polynomial/table={rp}/{rt} "
              f"kernel={nullity} values={values} jets={jets} at all {len(points)} points")


check(1, 0b111, 2)   # F4, x^2+x+1
check(2, 0b1011, 5)  # F8, x^3+x+1
