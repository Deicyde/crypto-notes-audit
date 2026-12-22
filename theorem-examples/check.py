"""Independent checks for notes 141 and 154. Python 3.10+, standard library only."""
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb


def binary_taylor(size, table):
    """Enumerate Definition 1.1 identities, requiring idempotence as in Section 5."""
    def w(x, y):
        return table[size * x + y]
    if any(w(x, x) != x for x in range(size)):
        return False
    sides = list(product((0, 1), repeat=2))
    for i in range(2):
        if not any(
            left[i] == 0 and right[i] == 1 and
            all(w(pair[left[0]], pair[left[1]]) == w(pair[right[0]], pair[right[1]])
                for pair in product(range(size), repeat=2))
            for left in sides for right in sides
        ):
            return False
    return True


def levels():
    d, r, arity = 3, 2, 2
    tables = {s: set(product(range(s), repeat=s ** arity)) for s in range(1, d + 1)}
    taylor = {s: {op for op in tables[s] if binary_taylor(s, op)} for s in tables}
    assert [len(taylor[s]) for s in tables] == [1, 2, 27]
    M = sum(comb(d, s) * len(taylor[s]) for s in tables)
    # The instance contains all 27 three-element Taylor tables as domains.
    # All smaller tables count. Equal-sized surjections are permutations.
    same_size = set()
    for op in taylor[d]:
        for pi in permutations(range(d)):
            renamed = [None] * (d * d)
            for x, y in product(range(d), repeat=2):
                renamed[d * pi[x] + pi[y]] = pi[op[d * x + y]]
            same_size.add(tuple(renamed))
    assert same_size == taylor[d]
    height = sum(len(tables[s]) for s in tables if s < d) + len(same_size)
    L = 2 ** d * d ** (d ** arity)
    K = r * (2 ** d * r) ** (d * r)
    N = max(arity ** d, 3 * d)
    paper, checked = K + M * N, K + L * N
    assert (M, height, L) == (36, 44, 157464)
    assert (paper, checked) == (33554756, 34971608)
    assert not height < M  # The height hypothesis of levelSuffices at h=M.
    print(f'141: Taylor counts 1, 2, 27. M={M}, height={height}, listLength={L}.')
    print(f'141: K={K}, N={N}. Paper level={paper}, Lean level={checked}, gap={checked-paper}.')
    # Symbolic cardinality check only. See README.md for the one-row table proof.
    variables = paper + 1
    assert paper < variables <= checked
    print(f'141: A set of {variables} variables is checked only at the higher level.')


def singleton():
    """One value, one variable, impossible unary constraint, any level k >= 1."""
    # None represents no assignment. Value 0 is the only total assignment.
    relation = set()
    candidates = [None, 0]
    start = {z for z in candidates if z is None or (z,) in relation}
    assert start == {None} and (0,) not in relation

    def extends(z, Z, p):
        for weights in product(range(p), repeat=len(candidates)):
            mu = dict(zip(candidates, weights))
            if mu[0] != mu[None]:  # marginal
                continue
            if any(mu[y] != 0 for y in candidates if y not in Z):  # support
                continue
            if mu[z] == 1:  # only one assignment for each scope
                return True
        return False

    def prune_until_stable(primes):
        Z = start
        while True:
            next_Z = {z for z in Z if all(extends(z, Z, p) for p in primes)}
            if next_Z == Z:
                return Z
            Z = next_Z
    assert prune_until_stable([]) == {None}      # d=1
    assert prune_until_stable([2]) == set()      # d=2
    print('141: Unsatisfiable singleton instance. d=1 accepts, d=2 rejects.')


def perturbation():
    """Check admissibility arithmetic exactly, without allocating the enormous graph."""
    d, v, h = 3, 4, 1
    vertices = range(v)
    edges = list(combinations(vertices, 2))
    assert all(sum(x in e for e in edges) == d for x in vertices)
    for size in range(v // 2 + 1):
        for T in combinations(vertices, size):
            cut = sum((i in T) != (j in T) for i, j in edges)
            assert cut >= h * len(T)
    lam = 2 ** (16 * d * (3 * d + 2) // h)
    L = 2 ** (d + 4) * (d + 4) ** 2 * lam ** 4
    assert L == 49 * 2 ** 2119
    n = v * (d + 2 * L)
    # Blowing up K4 gives K_n. Pair (0,1),(2,3),...,(n-2,n-1).
    assert n % 2 == 0 and n >= 2
    # The singleton cut {0} crosses precisely the pair (0,1).
    singleton_cut = {0}
    crossing = {(x, x ^ 1) for x in singleton_cut if x ^ 1 not in singleton_cut}
    assert crossing == {(0, 1)}
    slack = len(crossing) - 1
    radius = Fraction(1, 2 ** (v // 2 + 1))
    changed = slack - radius
    assert slack == 0 and abs(changed - slack) == radius and changed == Fraction(-1, 8)
    print(f'154: K4, d=3, h=1, L=49*2^2119. Singleton slack={slack}, '
          f'radius={radius}, perturbed entry={changed}.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run Python without optimization to enable assertions.')
    levels()
    singleton()
    perturbation()
