"""Exact local checks for the two clause simulations in Note 176.

Positive i denotes x_i and negative i denotes 1 - x_i. Sparse polynomials
keep x_i^2 distinct from x_i. A monomial is a sorted tuple of indices.
"""
from itertools import product


def add(*terms):
    out = {}
    for p in terms:
        for monomial, coeff in p.items():
            out[monomial] = out.get(monomial, 0) + coeff
    return {k: v for k, v in out.items() if v}


def multiply(p, q):
    return add(*({tuple(sorted(a + b)): u * v}
                 for a, u in p.items() for b, v in q.items()))


def literal(w):
    return {(w,): 1} if w > 0 else {(): 1, (-w,): -1}


def clause(ws):
    # Both formal systems take the set of signed literals.
    return add({(): -1}, *(literal(w) for w in set(ws)))


def check(t, loops, charge):
    q = 2**t
    slots = t + 1 + q
    views = tuple(product(range(q), range(2), range(2)))

    def name(j, i):
        return 1 + j * slots + i

    def excludes(j, view):
        address, pointer, value = view
        bits = [(address >> i) & 1 for i in range(t)] + [pointer, value]
        names = [name(j, i) for i in range(t + 1)] + [name(j, t + 1 + address)]
        return {(-x if bit else x) for bit, x in zip(bits, names)}

    # Make each crossing view explicit. The first pointer bit controls
    # the total parity. All addresses are zero, so changing that bit
    # never renames the addressed cells.
    def crossings(parity):
        return set().union(*(excludes(loops+j, (0, parity if j == 0 else 0, 0))
                             for j in range(8 - 2*loops)))

    variants = (crossings(0), crossings(1))
    cross = variants[1-charge]
    bad = clause(cross)
    leaves = set()
    tautologies = 0
    for ports in product(views, repeat=2 * loops):
        odd = sum(b ^ c for _, b, c in ports) % 2
        crossing = variants[odd ^ (1-charge)]
        first_bit = int(-name(loops, t) in crossing)
        assert (odd ^ first_bit) != charge
        extra = set().union(*(excludes(i // 2, p) for i, p in enumerate(ports)))
        lhs = clause(crossing | extra)
        if all(ports[2*j] == ports[2*j+1] for j in range(loops)):
            assert not odd
            assert lhs == add(bad, *(literal(w) for w in extra))
            leaves.add(frozenset(extra))
        else:
            pair = next(w for w in extra if -w in extra)
            rest = (crossing | extra) - {pair, -pair}
            assert lhs == add(*(literal(w) for w in rest))
            tautologies += 1
    assert len(leaves) == len(views)**loops
    assert tautologies + len(leaves) == len(views)**(2 * loops)

    def tree(path):
        j, i = divmod(len(path), t + 2)
        root = clause(cross | set(path))
        if j == loops:
            leaves.remove(frozenset(path))
            return root, 1, 1
        if i == t + 1:
            offset = j * (t + 2)
            address = sum((path[offset + h] < 0) << h for h in range(t))
            i += address
        x = name(j, i)
        left, ls0, bc0 = tree(path + (x,))
        right, ls1, bc1 = tree(path + (-x,))
        assert left == add(root, literal(x)) and right == add(root, literal(-x))
        assert all(len(m) <= 1 for p in (root, left, right) for m in p)
        # The left child is the parent when x=0, the right when x=1.
        # This also witnesses the semantic two-premise cut.
        combined = add(multiply(literal(-x), left), multiply(literal(x), right),
                       {(x, x): 2, (x,): -2})
        assert combined == root
        return root, ls0 + ls1 + 4, bc0 + bc1 + 1

    root, ls, bc = tree(())
    assert root == bad and not leaves
    r = len(views)**loops
    assert (ls, bc) == (5*r - 4, 2*r - 1)
    print(t, loops, charge, r*r, tautologies, r, ls, bc)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    print("address_bits loops charge port_tuples tautological matched LS_tree_lines LSbc_tree_lines")
    for bits in range(3):
        for count in (1, 2):
            for charge in (0, 1):
                check(bits, count, charge)
