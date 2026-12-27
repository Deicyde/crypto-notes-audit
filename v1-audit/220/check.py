"""Small numerical checks of the correlated-coin calculations. Requires NumPy."""
from fractions import Fraction as F
from functools import reduce
from itertools import product
import numpy as np

rng = np.random.default_rng(220)
tol = 2e-10

# Direct sum over coin pairs and strings, including the worst couplings.
for d, t, alpha in product((2, 4, 8), (1, 2, 3), (F(0), F(1, 2), F(1))):
    masses = [F(0), F(0)]
    for i, j, x, y in product(range(2), range(2), range(d), range(d)):
        weight = F(1, d**t) if i != j else F(x == y)
        masses[i != j] += weight * (alpha if i != j else 1-alpha) / (2*d*d)
    q = masses[1] / sum(masses)
    assert q == alpha / ((1-alpha)*d**(t-1)+alpha)
    if (d, t) == (2, 2):
        print(f"D=2 t=2 alpha={alpha} posterior={q}")


# Complementary strings with equal coins annihilate every term.
for d in (2, 4, 8):
    assert sum(F(x == d-1-x, d) for x in range(d)) == 0

# In one input C,D share a coin and draw independent uniform one-bit strings.
# The mirror draws another such record. Multiply both two-spare weights.
records = list(product(range(2), repeat=3))
equal = total = F(0)
for i, j in product(records, repeat=2):
    weight = F(i[1:] == j[1:]) if i[0] == j[0] else F(1, 4)**2
    total += weight
    if i == j:
        equal += weight
assert equal / total == F(4, 5)
print(f"shared fair coin: both records match with probability {equal / total}")


def kron(*args):
    return reduce(np.kron, args)


def h(p):
    p = np.ravel(p)
    assert abs(p.sum() - 1) < tol and p.min() >= -tol
    p = p[p > 1e-13]
    return -p @ np.log2(p)


def s(rho):
    return h(np.linalg.eigvalsh(rho))


def vectors(d):
    if d == 3:
        alt = np.fft.fft(np.eye(d)) / np.sqrt(d)
    else:
        alt = np.array([[(-1)**((i & j).bit_count()) for i in range(d)]
                        for j in range(d)]) / np.sqrt(d)
    return [np.outer(x, x.conj()) for x in np.vstack((np.eye(d), alt))]


def mixed(n, r):
    t = rng.normal(size=(n, r)) + 1j*rng.normal(size=(n, r))
    return (t @ t.conj().T) / np.linalg.norm(t)**2


def contraction(p, u, side):
    initial = h(p) + sum(w*s(r) for w, r in zip(p, side))
    return [initial - s(sum(w*kron(r, *([q]*j))
                            for w, q, r in zip(p, u, side))) for j in (1, 2)]


for d in (2, 3, 4):
    u = vectors(d)
    for trial in range(25):
        p = rng.dirichlet(np.ones(2*d))
        l1, l2 = contraction(p, u, [mixed(2, 1+i%2) for i in range(2*d)])
        assert -tol <= l2 <= l1/d + tol
    print(f"D={d} side information, 25 checks passed")
    if d != 3:
        l1, l2 = contraction(np.full(2*d, 1/(2*d)), u, [np.eye(1)]*(2*d))
        assert abs(l1-1) < tol and abs(l2-1/d) < tol
        print(f"  uniform real bases L1={l1:.6f} L2={l2:.6f}")

# The same two hidden labels can be viewed as two blocks in one family,
# or one block each in C and D. E is an independent conditional A marginal.
u = vectors(2)
labels = list(product(range(4), repeat=2))
for mode in ("equal", "opposite", "unrestricted"):
    p = rng.random(16)
    for i, (x, y) in enumerate(labels):
        if mode != "unrestricted" and (x//2 == y//2) != (mode == "equal"):
            p[i] = 0
    p /= p.sum()
    l1, l2 = contraction(p, [kron(u[x], u[y]) for x, y in labels], [np.eye(1)]*16)
    assert -tol <= l2 <= l1/2 + tol
    ab = [mixed(4, 1) for _ in labels]
    a = [np.trace(t.reshape(2, 2, 2, 2), axis1=1, axis2=3) for t in ab]
    rho = sum(w*kron(r, u[x], u[y], e) for w, (x, y), r, e in zip(p, labels, ab, a))

    def entropy(key):
        t = rho.reshape((2,)*10)
        for i in reversed(range(5)):
            if "ABCDE"[i] not in key:
                t = np.trace(t, axis1=i, axis2=i + t.ndim//2)
        return s(t.reshape(2**len(key), -1))

    def info(x, y, z=""):
        return entropy(x+z) + entropy(y+z) - entropy(z) - entropy(x+y+z)

    zy = (info("A", "B") + 2*info("C", "D", "A") + info("C", "D", "B")
          + info("A", "C", "D") + info("A", "D", "C") - info("C", "D"))
    loss = info("AB", "E", "CD")
    r = sum(s(sum(w*kron(u[z[k]], u[z[k]]) for w, z in zip(p, labels))) - entropy(v)
            for k, v in enumerate("CD"))
    assert abs(l1 - (h(p) - entropy("CD"))) < tol
    assert -tol <= loss <= l1 + tol and l1 <= 2*r + tol
    assert zy + 3*loss >= -tol and zy + 6*r >= -tol
    print(f"{mode}: I(AB;E|CD)={loss:.6f} H(Z|CD)={l1:.6f} 2r={2*r:.6f} ZY={zy:.6f}")

# Form the mirror via Psi Psi^* directly. Group rows by two recorded labels.
# Each target has two spares. Auxiliary qubit density may depend on both labels.
basis = [np.array(x, dtype=complex) for x in
         ([1, 0], [0, 1], [2**-0.5, 2**-0.5], [2**-0.5, -2**-0.5])]
for mode in ("independent", "correlated", "equal", "opposite"):
    p = np.ones(16) if mode == "independent" else rng.random(16)
    for i, (x, y) in enumerate(labels):
        if mode in ("equal", "opposite") and (x//2 == y//2) != (mode == "equal"):
            p[i] = 0
    p /= p.sum()
    rows = []
    for w, (x, y) in zip(p, labels):
        m = np.eye(2, dtype=complex)
        if mode != "independent":
            m = rng.normal(size=(2, 2)) + 1j*rng.normal(size=(2, 2))
        rows.append(np.sqrt(w)*kron(basis[x], basis[x], basis[y], basis[y],
                                    m/np.linalg.norm(m)))
    psi = np.vstack(rows)
    mass = (abs(psi @ psi.conj().T)**2).reshape(16, 2, 16, 2).sum(axis=(1, 3))
    mass /= mass.sum()
    good = np.trace(mass)
    assert good >= 4/9 - tol
    if mode == "independent":
        assert abs(good - 4/9) < tol
    print(f"{mode}: both records match with probability {good:.6f}")
