"""Compare the source and strict conventions on exact input words.

For the first set of samples k >= number of states. The second complete automaton
can therefore copy the first with unused states added. A deterministic
partial table has a completion iff the prescribed transitions are in
range, agree and there is a start state. The acceptance list defines a
set of existing states under the source's ReducesTo.
"""
from functools import lru_cache
from itertools import product


def check(w):
    assert len(w) >= 5 and all(0 <= i < len(w) for i in w)
    k, s, a, start, f = w[:5]
    assert k >= s > 0 and start < s
    exact = 5 + f <= len(w) and (len(w) - 5 - f) % 3 == 0
    if not exact:
        return False,False
    assert len(w[5:5+f]) == f
    rows = [w[i:i+3] for i in range(5+f,len(w),3)]
    table = {}
    strict = a > 0 and k <= s
    finals = w[5:5+f]
    strict &= all(q < s for q in finals) and len(set(finals)) == f
    for q,b,r in rows:
        if q >= s or b >= a or r >= s or ((q,b) in table and table[q,b] != r):
            return False,False
        strict &= (q,b) not in table
        table[q,b] = r
    return True,strict

cases = [
    ('one loop', [1,1,1,0,0,0,0,0], (True,True)),
    ('repeated loop', [1,1,1,0,0,0,0,0,0,0,0], (True,False)),
    ('nonexistent final', [1,1,1,0,1,1], (True,False)),
    ('repeated final', [1,1,1,0,2,0,0], (True,False)),
    ('empty alphabet', [1,1,0,0,0], (True,False)),
    ('extra target state', [2,1,1,0,0], (True,False)),
    ('conflicting transitions', [2,2,1,0,0,0,0,0,0,0,1], (False,False)),
    ('incomplete triple', [1,1,1,0,0,0,0], (False,False)),
]
for name,w,expected in cases:
    old,new=check(w)
    assert (old,new)==expected
    print(f'{name} {w} original={int(old)} strict={int(new)}')
for r in range(513):
    assert check([1,1,1,0,0]+[0,0,0]*r)==(True,r<=1)
print('Loop counts 0 through 512 matched.')


# Independent cross-check of the insertion map. On the original word try
# all completions. On the modified word try all assignments of state labels.
@lru_cache(None)
def minimum(s, a, start, finals, table):
    if -1 in table:
        i = table.index(-1)
        return min(minimum(s, a, start, finals, table[:i] + (t,) + table[i+1:])
                   for t in range(s))
    # Reachable states in this completion.
    reached = {start}
    for _ in range(s):
        reached |= {table[q*a+b] for q in reached for b in range(a)}
    # Refine by which words of increasing length distinguish pairs.
    labels = [q in finals for q in range(s)]
    for _ in range(s):
        classes = {}
        labels = [classes.setdefault((labels[q],) + tuple(labels[table[q*a+b]]
                   for b in range(a)), len(classes)) for q in range(s)]
    return len({labels[q] for q in reached})


def labelled(w):
    k, s, a, start, m = w[:5]
    assert all(0 <= q < len(w) for q in w)
    finals = w[5:5+m]
    assert len(finals) == m and (len(w)-5-m) % 3 == 0
    rows = [w[i:i+3] for i in range(5+m, len(w), 3)]
    assert len({(q,b) for q,b,_ in rows}) == len(rows)
    assert all(q < s and b < a and t < s for q,b,t in rows)
    for label in product(range(k+1), repeat=s):
        if label[start] == k:
            continue
        # k is the marker for a state outside the proposed subautomaton.
        final = {}
        if any(final.setdefault(c, q in finals) != (q in finals)
               for q,c in enumerate(label) if c < k):
            continue
        dest = {}
        if all(label[t] < k and dest.setdefault((label[q],b), label[t]) == label[t]
               for q,b,t in rows if label[q] < k):
            return True
    return False


answers = [0, 0]
for s,a in product(range(1,4), range(1,3)):
    for start,mask in product(range(s), range(1<<s)):
        finals = tuple(q for q in range(s) if mask & (1<<q))
        for table in product(range(-1,s), repeat=s*a):
            size = minimum(s, a, start, finals, table)
            edges = [v for i,t in enumerate(table) if t != -1 for v in (i//a, i%a, t)]
            for k in range(1,s+1):
                w = [k,s,a,start,len(finals),*finals,*edges]
                assert max(w) < len(w)
                y = w[:4] + [w[4]+1,w[1]] + w[5:]
                bad = [q for q in y[5:5+y[4]] if q >= y[1]]
                assert bad == [s] and len(y) == len(w)+1
                yes = labelled(y)
                assert yes == (size <= k)
                # A strict neighbor differs only at position 1. The extra
                # accepting state now exists, with no listed edge to or from it.
                z = y[:1] + [s+1] + y[2:]
                assert [i for i,(b,c) in enumerate(zip(y,z)) if b != c] == [1]
                assert all(q < z[1] for q in z[5:5+z[4]])
                assert labelled(z) == yes
                answers[yes] += 1
        minimum.cache_clear()
print(f'{sum(answers)} paired inputs matched. Original yes {answers[1]}, no {answers[0]}.')
print('Every modified input failed the accepting-state range check.')
print('Increasing the state count alone restored validity and preserved all original answers.')
