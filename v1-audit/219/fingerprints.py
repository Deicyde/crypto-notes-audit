"""Note 219. Exact counts in a reduced instance and rational certificates at scale."""
from fractions import Fraction as F
from itertools import product
from math import prod


def small():
    # Two blocks, two groups per block, two slots per group, two labels per slot.
    def one(offset):
        return {0} | {a | b for j in (offset, offset + 4)
                      for a in (0, 1 << j, 2 << j)
                      for b in (0, 4 << j, 8 << j)}

    family = {x | y | m for x, y, m in product(one(0), one(8), (0, 1 << 16, 2 << 16))}
    b = F(1, 10)
    threshold = F(30, 47)
    delta = 1 - threshold
    data = (1 << 16) - 1
    full = (1 << 18) - 1
    cap = 18*b/delta
    bits = [1 << i for i in range(18)]
    faces = sorted(family, key=lambda f: (f.bit_count(), f))
    assert len(faces) == 867
    for W in [full, data ^ 1]:
        z = {f: sum(b**((u ^ f).bit_count()) for u in faces
                    if f & u == f and not (u ^ f) & ~W) for f in faces}
        gamma = {f: sum(x for x in bits if x & W and not x & f
                        and z.get(f | x, 0) > threshold*z[f]) for f in faces}
        if W == full:
            assert all(z[x] == threshold*z[0] for x in bits[:16])
            assert gamma[0] == full ^ data
        # Positive unequal weights test the encoding independently of symmetry.
        weights = {x: F(i+2, i+4) for i, x in enumerate(bits)}
        weight = lambda f: prod(weights[x] for x in bits if x & f)
        candidates = [f for f in faces if f.bit_count() <= cap]
        choices = {}
        for u in faces:
            if u & ~W:
                continue
            valid = [f for f in candidates if not f & ~u and not (u ^ f) & ~gamma[f]]
            assert valid
            choices[u] = valid
        if W == full:
            largest = [u for u in choices if u & ~data == 0 and u.bit_count() == 4]
            assert len(largest) == 64
            for u in largest:
                sizes = [f.bit_count() for f in choices[u]]
                assert min(sizes) == 2 and sizes.count(2) == 4
        enc = {(v[0], u ^ v[0]) for u, v in choices.items()}
        assert len(enc) == len(choices)
        mass = sum(weight(u) for u in choices)
        assert mass == sum(weight(f)*weight(rest) for f, rest in enc)
        all_enc = sum(len(v)*weight(u) for u, v in choices.items())
        upper = sum(weight(f)*prod(1+weights[x] for x in bits if x & gamma[f])
                    for f in candidates)
        assert mass < all_enc <= upper
        print('reduced W', W.bit_count(), 'faces', len(enc), 'encodings',
              sum(map(len, choices.values())), 'mass', mass, 'envelope', upper)


def floor_root(n, r):
    lo, hi = 0, 1 << ((n.bit_length()+r-1)//r)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**r <= n:
            lo = mid
        else:
            hi = mid
    assert lo**r <= n < (lo+1)**r
    return lo


def actual(r):
    assert r & (r-1) == 0
    p = 32*r*4**r
    rho, delta = F(1, 2*p), F(1, 16*p)
    d = 2**(6*r*r-3*r)
    assert 6*(r-1)**2 < (2*d).bit_length()-1 <= 6*r*r
    # log(2) = 2 atanh(1/3). The tail is at most 9/8 of the next term.
    length = 2*r
    lower = sum(F(2, (2*i+1)*3**(2*i+1)) for i in range(length))
    upper = lower + F(9, 8)*F(2, (2*length+1)*3**(2*length+1))
    power = (8*p).bit_length()-1
    assert 2**power == 8*p
    ll, lu = power*lower, power*upper
    ql = floor_root(int(4*p*d*ll), r)
    qu = 1 + floor_root(int(4*p*d*lu), r)
    assert ql**r <= 4*p*d*ll < 4*p*d*lu < qu**r
    kl, ku = F(d, 2*qu), F(d, 2*ql)
    t = int(kl/(1+F(2,p)))
    s = (d-1)//t
    H = (2**(6*r+49)*r**6)**(5*r)*d**5
    n = (p*t*s+1)*H
    assert p*p <= s and t*s+1 <= d <= n
    assert 1+F(2,p) <= kl/t <= ku/t <= 1+F(3,p)
    assert F(t,1)/ku > 1-F(3,p)
    # Direct enclosure using h = q^(r-1)/n and b = rho^2 h/(32 ell).
    al, au = F(H*ql**(r-1),n), F(H*qu**(r-1),n)
    bl, bu = rho**2 * al/(32*lu), rho**2 * au/(32*ll)
    assert bu < delta
    assert 1+(p-1)*s*bl/(1+s*bl) > 1/(1-delta)
    assert t*(s-1)*H > rho*n/2 > H
    assert s*al > 1 and (1+s*al) >= 2
    # Log of the common data partition function per block exceeds both budgets.
    assert (p.bit_length()-2)*lower+s*(al-au**2/2) > 2*rho*qu**(r-1)/t
    print('actual r',r,'dimension bits',d.bit_length(),'layers bits',H.bit_length(),
          'blocks bits',t.bit_length(),'t/k > 1 - 3/'+str(p), 'no split')


if __name__ == '__main__':
    small()
    for r in (16, 32, 64):
        actual(r)
