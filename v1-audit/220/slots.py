"""Integer certificates for the four-label sample argument, including all smaller layouts."""
from itertools import product

LABELS = 'abcd'
V = [0,2,2,4,2,3,3,4,2,3,3,4,3,4,4,4]
CORE = {'cd': 'ac ad bc bd acd bcd'.split(), 'ac': 'ab bc ad bd cd acd bcd'.split()}
NEEDED = 'a b c d ab ac ad bc bd acd bcd abcd'.split()

# Values in increasing mask order. The four unprimed positions come first,
# followed by the primed positions outside B in alphabetical order.
# Each hexadecimal digit is one entropy multiplied by the common denominator.
CERT = {
    ('', ''): (1, '0224233423343444244645564556566624464556455656664668677867787888244645564556566635575667566767773557566756676777466867786778788824464556455656663557566756676777355756675667677746686778677878883557566756676777466867786778788846686778677878884668677867787888'),
    ('a', ''): (2, '0448466846686888488c8aac8aacaccc468a789a789a9aaa68ac9abc9abcbccc468a789a789a9aaa68ac9abc9abcbccc68ac9abc9abcbccc88ccaaccaacccccc'),
    ('c', ''): (2, '0448466846686888477a688a799a8aaa477a688a799a8aaa8aac8aacacccaccc477a688a799a8aaa699c8aac9bbcaccc699c8aac9bbcaccc8aac8aacacccaccc'),
    ('ab', ''): (1, '0224233423343444233423343444344423343444233434443444344434443444'),
    ('abc', ''): (1, '02242334233434442334344423343444'),
    ('acd', ''): (1, '02242334233434442424343434344444'),
    ('abcd', ''): (1, '0224233423343444'),
    ('cd', 'ac'): (1, '0224243423343444234545553445455524353545344545554555455545554555'),
    ('cd', 'ad'): (1, '0224233424343444234534454555455524353445354545554555455545554555'),
    ('cd', 'bc'): (1, '0224234423343444234534553445455524354555344545554555455545554555'),
    ('cd', 'bd'): (1, '0224233423443444234534453455455524353445455545554555455545554555'),
    ('cd', 'acd'): (1, '0224233423343344224433443344334424353445344544554455445544554455'),
    ('cd', 'bcd'): (1, '0224233423343434234534453445454524243434343434344545454545454545'),
    ('ac', 'ab'): (1, '0223233423343444233434453445455523343445344545553445445545455555'),
    ('ac', 'bc'): (1, '0224234423343444243544554545555523453455344545553445445545455555'),
    ('ac', 'ad'): (1, '0224233424343444243534453545455524353445354545553445445545455555'),
    ('ac', 'bd'): (1, '0224233423443444243534454555455523453445345545554455445555555555'),
    ('ac', 'cd'): (1, '0224233423344444243534454545555523454455344555553445445545455555'),
    ('ac', 'acd'): (1, '0224233423343344243534453445445523343344233433443445445534454455'),
    ('ac', 'bcd'): (1, '0224233423343434243534454545454523453445344545453445344545454545'),
}


def mask(t):
    return sum(1 << LABELS.index(v) for v in t)


def basic(h):
    assert h[0] == 0 and len(h) & (len(h)-1) == 0
    for i,x in enumerate(h):
        for j,y in enumerate(h):
            assert h[i|j] >= x
            assert h[i|j]+h[i&j] <= x+y


def exact(B, omit, den, values):
    A = ''.join(v for v in LABELS if v not in B)
    small = [int(v,16) for v in values]
    assert len(small) == 16 << len(A)

    def primed(w):
        return sum(16 << i for i,v in enumerate(A) if w & mask(v))

    # Add the unused primed copies of B as trivial systems.
    h = [small[(j & 15) | primed(j >> 4)] for j in range(256)]
    basic(h)
    b = mask(B)
    for w in range(16):
        if omit and w == mask(omit):
            continue
        assert h[w] == h[(w & b) | ((w & ~b) << 4)] == den*V[w]
    cond = h[15 | ((15 ^ b) << 4)] - h[b | ((15 ^ b) << 4)]
    assert cond >= den*(V[15]-V[b])


def laminar(x,y):
    return x <= y or y <= x or x.isdisjoint(y)


def fits(B, core, sizes, choose=None):
    fixed = [frozenset((v,sizes[v]+2) for v in B),
             frozenset((v,sizes[v]+2*(v in B)) for v in LABELS)]
    def build(i):
        if i == len(core):
            return True
        w = core[i]
        ranges = [range(1, sizes[v]+int(v not in B)) for v in w]
        for slots in product(*ranges):
            if choose and any(choose(w,v) != j for v,j in zip(w,slots)):
                continue
            row = frozenset(zip(w,slots))
            if all(laminar(row, x) for x in fixed):
                fixed.append(row)
                if build(i+1):
                    return True
                fixed.pop()
        return False
    return build(0)


def upstream(w,v):
    if w in ('ad','acd'):
        return 2
    if w in ('bc','bcd'):
        return 2 if v == 'b' else 3
    return 3 if w == 'ab' else 1


basic(V)
assert -V[1]-2*V[4]-2*V[8]-V[3]+3*V[5]+3*V[9]+V[6]+V[10]+3*V[12]-4*V[13]-V[14] == -1
for (B,omit),(den,data) in CERT.items():
    exact(B,omit,den,data)
print(len(CERT), 'sample tables on eight sites,', 256**2*len(CERT), 'subset pairs')
covered = set()
for B in sorted({B for B,_ in CERT}, key=lambda s: (len(s),s)):
    assert {w for b,w in CERT if b==B} == set(CORE.get(B,['']))
    for perm in (a+c for a in ('ab','ba') for c in ('cd','dc')):
        def change(w):
            return ''.join(sorted(perm[LABELS.index(v)] for v in w))
        for i,j in enumerate(V):
            assert V[mask(change(''.join(v for k,v in enumerate(LABELS) if i>>k & 1)))] == j
        covered.add(change(B))
assert len(covered) == 16
print('All', len(covered), 'choices of B covered up to the indicated relabelings')
for B,core in CORE.items():
    for extra in ('', *LABELS):
        sizes = {v:3 + extra.count(v) for v in LABELS}
        assert not fits(B, core, sizes)
    print('B =', B, 'no fit at 24 or 26 sites for', ', '.join(core))
assert fits('cd', NEEDED, dict(zip(LABELS,(3,3,4,4))), upstream)
print('All 12 published rows pass at 28 sites')
