"""One positive 3-clause (x,x,x), q = M = 1. Direct check of Note 173's six clause families."""
from collections import Counter

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

K = 11
R = range(K)
# The root-to-variable chain and the three variable-to-clause chains.
links = [("root","x")] + [("x","clause")]*3
counts = Counter()
clauses = []


def emit(family, *lits):
    assert 1 <= len(lits) <= 3
    counts[family] += 1
    clauses.append(lits + (lits[-1],)*(3-len(lits)))


def color(table,r):
    return ("color",table,r,0)


def matched(ch,r,s):
    return ("match",ch,0,r,s)


def carried(j,r):
    return ("carried",0,j,0,r)


def aux(ch,f,r,i):
    return ("aux",ch,0,f,r,i)


values = {}
for r in R:
    for table in ("root","x","clause"):
        values[color(table,r)] = r != 0
    values["value","x",r] = True
    for j in range(3):
        values[carried(j,r)] = True
    emit("root",(color("root",r),r!=0))
    emit("row",*((carried(j,r),True) for j in range(3)))

for ch,(a,b) in enumerate(links):
    for r in R:
        for s in R:
            p = matched(ch,r,s)
            values[p] = (r == s)
            for sign in (False,True):
                emit("sameColor",(p,False),(color(a,r),not sign),(color(b,s),sign))
                if ch:
                    emit("sameValue",(p,False),(("value","x",r),not sign),(carried(ch-1,s),sign))
        for f in (False,True):
            pairs = [matched(ch,r,s) if f else matched(ch,s,r) for s in R]
            e = [aux(ch,f,r,i) for i in range(K+1)]
            for i,bit in enumerate(e):
                values[bit] = (r < i)
            emit("somePartner",(e[0],False))
            for s in R:
                emit("somePartner",(e[s],True),(pairs[s],True),(e[s+1],False))
                for t in R:
                    if s != t:
                        emit("onePartner",(pairs[s],False),(pairs[t],False))
            emit("somePartner",(e[K],True))

used = {v for clause in clauses for v,_ in clause}
extra = {color(("inner",ch,i),r) for ch in range(4) for i in (0,1) for r in R}
assert used == set(values) and used.isdisjoint(extra)
assert len(used) == 1617 and len(extra) == 88 and len(clauses) == 12540
print("Clause counts:",dict(sorted(counts.items())))
print(f"{len(clauses)} clauses, {len(used)} variables occurring, {len(extra)} additional declared bits")
for uncolored in range(K+1):
    # Assign every extra table the same pattern. None of these bits occurs.
    assignment = values | {v: v[2] >= uncolored for v in extra}
    assert all(any(assignment[v] == b for v,b in clause) for clause in clauses)
    assert all(sum(not assignment[color(t,r)] for r in R) == 1 for t in ("root","x","clause"))
    assert all(sum(not assignment[color(("inner",ch,i),r)] for r in R) == uncolored
               for ch in range(4) for i in (0,1))
print("All 12 choices of 0 through 11 uncolored rows on each extra table passed.")
print("With the occurring variables fixed, all 2^88 extensions satisfy the clauses.")
