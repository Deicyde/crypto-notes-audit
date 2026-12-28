"""Finite checks for Note 203. Plain Python 3, no downloaded data."""
from itertools import product
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Enable assertions")


def field(p, f):
    # Polynomial basis in ascending order, f has implicit monic leading term.
    n = len(f)
    q = p**n
    F = range(q)
    digits = [[x//p**i % p for i in range(n)] for x in F]

    def pack(c):
        return sum((c[i] % p)*p**i for i in range(n))

    def mul(x, y):
        c = [0]*(2*n-1)
        for i, j in product(range(n), repeat=2):
            c[i+j] += digits[x][i]*digits[y][j]
        for j in reversed(range(n, len(c))):
            for i in range(n):
                c[j-n+i] -= c[j]*f[i]
        return pack(c)

    add = [[pack([u+v for u, v in zip(digits[x],digits[y])]) for y in F] for x in F]
    times = [[mul(x,y) for y in F] for x in F]
    assert all(sorted(row) == list(F) for row in times[1:])
    return F, add, times


def switched(q):
    # Start with two K(q,q) blocks and exchange two edges.
    edges = {(i, 2*q+j) for i,j in product(range(2*q),repeat=2) if i//q == j//q}
    edges -= {(0, 2*q), (q, 3*q)}
    edges |= {(0, 3*q), (q, 2*q)}
    V = set(range(4*q))
    assert all(sum(i in e for e in edges) == q for i in V)
    reached = {0}
    while True:
        extra = {i for e in edges if reached.intersection(e) for i in e}
        if extra <= reached:
            break
        reached |= extra
    assert reached == V
    first = set(range(q)) | set(range(2*q,3*q))
    cut = sum(len(first.intersection(e)) == 1 for e in edges)
    assert cut == 2 and 30*cut < q*len(first)
    h = {9:3, 16:4}[q]
    checked = 0
    # Marginal counts on each of the four blocks and inclusion of its
    # distinguished vertex determine the two internal-edge corrections.
    sizes = [(n, j) for j in (0,1) for n in range(j, q+j)]
    for (a,x),(b,y),(c,z),(d,w) in product(sizes, repeat=4):
        internal = a*c+b*d-x*z-y*w+x*w+y*z
        s = a+b+c+d
        assert 8*internal <= s*s + 8*h*s
        checked += 1
    print("q", q, "switched cut", Q(cut,q*len(first)), "profiles", checked)


def base_field(h, p, f):
    F, add, mul = field(p, f)
    q = h*h
    assert len(F) == q
    neg = [row.index(0) for row in add]
    inv = [0]+[row.index(1) for row in mul[1:]]

    def mat(A,B):
        a,b,c,d = A
        e,f,g,h = B
        return (add[mul[a][e]][mul[b][g]], add[mul[a][f]][mul[b][h]],
                add[mul[c][e]][mul[d][g]], add[mul[c][f]][mul[d][h]])

    def upper(x):
        return (1,x,0,1)

    def lower(x):
        return (1,0,x,1)

    def triple(A):
        a,b,c,d = A
        assert c
        x = mul[add[a][neg[1]]][inv[c]]
        z = mul[add[d][neg[1]]][inv[c]]
        return mat(mat(upper(x),lower(c)),upper(z))

    G = {A for A in product(F,repeat=4)
         for a,b,c,d in [A] if add[mul[a][d]][neg[mul[b][c]]] == 1}
    assert len(G) == q*(q*q-1)
    U,L = {upper(x) for x in F},{lower(x) for x in F}
    for z in F[1:]:
        twist = []
        for x in F:
            y = 1
            for _ in range(h):
                y = mul[y][x]
            twist.append(upper(mul[y][inv[z]]))
        assert set(twist) == U
    vertices = [set(),set()]
    edges = set()
    for A in G:
        if A[2]:
            assert triple(A) == A
        else:
            assert mat(triple(mat(A,lower(1))),lower(neg[1])) == A
        pair = tuple(min(mat(A,g) for g in part) for part in (U,L))
        edges.add(pair)
        for i in (0,1):
            vertices[i].add(pair[i])
    assert len(edges) == len(G)
    assert all(len(X)*q == len(G) for X in vertices)
    print("q",q,"all z",q-1,"edges and factorizations",len(edges),
          "vertices per part",len(vertices[0]))


def extension():
    # t^4 + t + 2 over F3. Nonzero characters use the constant term
    # of a*x as a linear functional, followed by a cube root of unity.
    F, add, mul = field(3, [2,1,0,0])
    char = [tuple(t % 3 for t in row) for row in mul]
    assert len(set(char)) == 81
    squares = {mul[t][t] for t in F[1:]}
    for a in F[1:]:
        assert len({tuple(char[a][i] for i in mul[s]) for s in squares}) == 40
    print("K=81 additive characters tested",len(char)-1,"orbit size",len(squares))


for size in (9,16):
    switched(size)
base_field(3,3,[1,0])
base_field(4,2,[1,1,0,0])
extension()
