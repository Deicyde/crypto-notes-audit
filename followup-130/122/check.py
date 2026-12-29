"""Check the equal-law argument for channel marginals on all 4 by 4 Boolean tables."""
from collections import Counter
from itertools import product

n = 2
m = 2**n
inputs = list(product(range(m), repeat=2))


def connected(f, coordinate):
    # Generate equivalence by sharing the relevant party's input or Carol's output.
    reached = {0}
    while True:
        xvalues = {inputs[j][coordinate] for j in reached}
        outputs = {f[j] for j in reached}
        new = {j for j, x in enumerate(inputs) if x[coordinate] in xvalues or f[j] in outputs}
        if new == reached:
            return len(new) == m*m
        reached = new


counts = Counter()
for f in product(range(2), repeat=m*m):
    rows = [sum(f[i*m:(i+1)*m]) for i in range(m)]
    cols = [sum(f[i::m]) for i in range(m)]
    balanced = all(m <= 3*v <= 2*m for v in rows + cols)
    a = any(0 < v < m for v in rows)
    b = any(0 < v < m for v in cols)
    constant = not any(f) or all(f)
    assert connected(f, 0) == (a or constant)
    assert connected(f, 1) == (b or constant)
    assert not balanced or (a and b)
    counts['tables'] += 1
    counts['balanced'] += int(balanced)
    counts['mixed'] += int(a and b)
    counts['both'] += int((a and b) or constant)
assert counts == {'tables': 65536, 'balanced': 90, 'mixed': 65506, 'both': 65508}
print(' '.join(f'{key} = {value}' for key, value in counts.items()))
