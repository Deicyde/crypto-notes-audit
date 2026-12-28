"""Independent finite check of the exact width criterion for two binary coordinates."""
from collections import Counter
from itertools import product

# A vector is 0..3, a set of vectors is a four-bit mask.
vectors = range(4)
full = 15
sets = range(16)


def subset(x, y):
    return (x & y) == x


def bits(x):
    return [v for v in vectors if x & (1 << v)]


def canonical(mask):
    # A bad set contained in a second one can never add a terminal obstruction.
    return tuple(i for i in sets if mask >> i & 1 and not (dominators[i] & mask))


dominators = [sum(1 << j for j in sets if i != j and subset(i, j)) for i in sets]
families = Counter(map(canonical, range(1 << 16)))
assert len(families) == 168


def survives(family, cubes):
    # Restriction of a partial assignment enlarges its completion set.
    legal = {x for x in cubes if not any(subset(x, f) for f in family)}
    while True:
        nxt = {x for x in legal
               if all(y in legal for y in cubes if subset(x, y))
               and all(any(y in legal and subset(y, x) for y in parts)
                       for t, parts in partitions.items() if subset(domain[x], t))}
        if nxt == legal:
            return full in legal
        legal = nxt


def has_tree(family, labels):
    # Independent closure on arbitrary DNF pairs. For a given negative label,
    # collect the positive vectors whose translates force some one constraint.
    possible = set()
    for neg in labels:
        good = sum(1 << a for a in vectors
                   if any(subset(sum(1 << (a ^ b) for b in bits(neg)), f)
                          for f in family))
        possible.update((pos, neg) for pos in labels if subset(pos, good))
    while (full, full) not in possible:
        # At OR, all eligible children can be taken together. Dual at AND.
        cover_p = [0] * 16
        cover_n = [0] * 16
        for p, n in possible:
            for sub in smaller[n]:
                cover_p[sub] |= p
            for sub in smaller[p]:
                cover_n[sub] |= n
        old = len(possible)
        possible.update((p, n) for p, n in product(labels, repeat=2)
                        if subset(p, cover_p[n]) or subset(n, cover_n[p]))
        if len(possible) == old:
            return False
    return True


for k in range(3):
    partitions = {s: {sum(1 << a for a in vectors if (a & s) == v)
                      for v in vectors if subset(v, s)}
                  for s in vectors if bin(s).count("1") <= k}
    domain = {c: s for s, parts in partitions.items() for c in parts}
    dnfs = {0}
    for c in domain:
        dnfs |= {c | x for x in dnfs}
    smaller = {n: [m for m in dnfs if subset(m, n)] for n in dnfs}
    tally = Counter()
    for family, count in families.items():
        strategy = survives(family, domain)
        tree = has_tree(family, dnfs)
        assert strategy != tree, (k, family, strategy, tree)
        tally["strategy" if strategy else "labels"] += count
    print(f"k={k} dnfs={len(dnfs)} strategies={tally['strategy']} "
          f"labelings={tally['labels']} disagreements=0")
print(f"{len(families)} antichains represent {sum(families.values())} families per width.")
