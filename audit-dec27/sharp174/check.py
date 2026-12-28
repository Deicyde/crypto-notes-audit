"""Small exact tests for the threshold construction. Variables start at 1."""
from itertools import combinations, product
from math import comb, prod


def seeds(k, h):
    root_count = 2**(k-1)
    # Heap indices plus one, so name 1 is reserved for the root unit.
    def build(node, path):
        if node >= root_count:
            yield frozenset(path)
            return
        yield from build(2*node, path + [node+1])
        yield from build(2*node+1, path + [-(node+1)])

    leaves = list(build(1, [1]))
    target = leaves[0]
    R = sorted(target)[:-2]
    a, b = sorted(target)[-2:]
    z = lambda i: root_count+i
    options = [list(combinations(R + [a] + [-z(j) for j in range(1, i-1)], k-2))
               for i in range(2,h+1)]
    assert len(target) == k and 1 in R
    for sets in product(*options):
        path = [frozenset([*R,a,z(1)])]
        for i,D in enumerate(sets,2):
            path.append(frozenset([-z(i-1),z(i),*D]))
        path.append(frozenset([*R,-z(h),b]))
        # All connector clauses must be legal leaves in a chain. No
        # clause order, filler ordering or path identifiers are retained.
        false = set(target)
        for i, C in enumerate(path[:-1], 1):
            assert z(i) in C and C - {z(i)} <= false
            false.add(-z(i))
        assert path[-1] <= false
        family = frozenset(leaves[1:] + path)
        assert len(family) == root_count+h
        assert all(len(set(map(abs,C))) == len(C) == k for C in family)
        # Knowing only the old name roles, recover connectors by order.
        pending = set(range(root_count+1,root_count+h+1))
        pairs = [(v,C) for C in family for v in C if v in pending]
        assert len(pairs) == h and len(dict(pairs)) == h
        for i in range(1,h+1):
            available = [v for v,C in pairs if v in pending and
                         all(-lit not in pending for lit in C)]
            assert available == [z(i)]
            pending.remove(z(i))
        yield family


def strict(family):
    unions = [0]
    j = len(family)
    for C in family:
        mask = sum(1 << (abs(v)-1) for v in C)
        unions += [u | mask for u in unions]
    assert unions[-1].bit_count() == j
    assert all(unions[i].bit_count() > i.bit_count() for i in range(1,2**j-1))
    return 2**j-2


for k,limit in [(3,6),(4,4),(5,2)]:
    total = checks = 0
    for h in range(1,limit+1):
        samples = set(seeds(k,h))
        assert len(samples) == prod(comb(k-3+i,k-2) for i in range(2,h+1))
        total += len(samples)
        checks += sum(strict(family) for family in samples)
    print(f'k={k} connectors=1..{limit} families={total} strict subfamilies={checks}')

# The 16 inputs from Example.lean with two six-leaf unit trees.
first = list(seeds(3,2))[1]
def shift(C):
    return frozenset(v + (6 if v > 0 else -6) for v in C)
other = {shift(C) for C in first}
tail = [(-1,-7,13),(-1,-13,14),(-1,-14,15),(-7,-14,-15)]
formula = list(first)+list(other)+tail
assert len(formula) == 16
failures = [0]*16
for a in range(1<<15):
    bad = [i for i,C in enumerate(formula) if not any(
        (a >> (abs(v)-1)) & 1 == (v>0) for v in C)]
    assert bad
    if len(bad) == 1:
        failures[bad[0]] += 1
assert all(failures)
print(f'15 variables, 32768 assignments, private witnesses per clause (sorted)={sorted(failures)}')
