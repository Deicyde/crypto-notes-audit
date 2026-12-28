"""Exact scalar checks of the two minimizations and the six ordered reindexings."""
from fractions import Fraction as Q
from itertools import permutations, product

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

p = 5
g = range(p)
pairs = list(product(g, repeat=2))
f = (0, 1, 0, 0, 4)
eps = Q(1, 60)


def odd(u):
    return all((u[x] + u[-x]) % p == 0 for x in g)


def discrepancy(u, a, b):
    return (u[a] - u[b] - u[a - b]) % p


def defect(u):
    return Q(sum(discrepancy(u, a, b) != 0 for a, b in pairs), p*p)


assert odd(f)
rho = defect(f)
assert rho == Q(12, 25)
support = {(a, b) for a, b in pairs if discrepancy(f, a, b)}
assert support == {(a, b) for a, b in pairs if a and b and a != b}

# Scalar subspaces are identified with dimensions 0 and 1.
cost = {}
for A in product((0, 1), repeat=p):
    if all(A[i] == A[-i] for i in g):
        uncovered = sum(not (A[a] or A[b]) for a, b in support)
        cost[A] = Q(uncovered, p*p) + eps * Q(sum(A), p)
base = (0, 1, 1, 1, 1)
assert [A for A in cost if cost[A] == min(cost.values())] == [base]
assert cost[base] == Q(1, 75)
w = sum(bool(base[b] or base[c] or (b, c) in support) for b, c in pairs)
assert Q(w, p*p) == Q(24, 25) > eps**2
assert Q(sum(base), p) <= rho / eps and 1 <= (2 + eps) * rho / eps**3
# In (b) the conditioning space contains every discrepancy. In (c) it is full.
assert all(base[a] or base[b] for a, b in support)
print("F5 scalar defect", rho, "even families", len(cost), "unique optimum", base)
print("First minimum", cost[base], "popular costs", Q(w, p*p), eps**2)

# Popular is full on both sides, hence every allowed block has zero cost.
choices = [(0,) + t for t in product(g, repeat=p-1)]
assert sum(map(odd, choices)) == p**2
bad = (0, 1, 0, 0, 0)
psi = tuple((a-b) % p for a, b in zip(f, bad))
assert not odd(psi) and discrepancy(psi, 1, 0) == 0
assert (psi[1] + psi[0] + psi[-1]) % p == 4
assert discrepancy(psi, 0, 1) == 1
print("Block minimizers", len(choices), "odd", sum(map(odd, choices)))
print("Unpaired: D(1,0)=0, triple sum=4, D(0,1)=1")

# X_a=Y_a=full and both popular spaces of codimension one.
# Check all Lemma 7.3 bounds separately from the preceding minimization.
d = 125
large = d*rho
assert large == 60
assert d <= large / eps and d-1 <= (2 + eps) * large / eps**3
assert 0 <= 2*eps*large and 1 == eps*large
movement = Q(sum(int(f[a] != psi[a]) + (d-1)*int(f[a] != 0) for a in g), p)
assert movement <= 10**6*large
assert defect(psi) == Q(2, 5) <= 43*eps*large <= Q(3, 4)*large
print("125-dimensional example: initial defect", large, "projected", defect(psi),
      "movement", movement)

# Verify the unmasked remainder before taking any quotient. Coordinatewise
# scalar identities suffice for the same equalities on arbitrary matrices.
count = 0
for i, j, k in permutations(range(3)):
    seen = set()
    for a, b in pairs:
        s = (a, -b % p, (b-a) % p)
        sign = 1 if i == 0 else -1
        x, y = sign*s[i] % p, -sign*s[j] % p
        assert (x-y) % p == -sign*s[k] % p
        seen.add((x, y))
        for xi in product(g, repeat=p):
            t = (-xi[a], xi[b], xi[a-b])
            lhs = discrepancy(f, a, b) + sum(t) - t[j] - t[k]
            rhs = sign * (discrepancy(f, x, y) - xi[x])
            assert (lhs-rhs) % p == 0
            count += 1
    assert seen == set(pairs)
print("Six bijections and", count, "unmasked scalar identities checked")

# In characteristic two oddness does not force vanishing at zero.
for binary in product(range(2), repeat=2):
    assert all(binary[-x] == -binary[x] % 2 for x in range(2))
    assert all((binary[0] - binary[b] - binary[-b]) % 2 == binary[0] for b in range(2))
print("F2 constant one is odd and has D(0,b)=1")
