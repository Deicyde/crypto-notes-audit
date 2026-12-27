"""Independent finite test of the one-state promise and of the one-word edit."""
from addition_rows import automaton
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def solvable(D, eq):
    for free in product(range(D),repeat=len(eq)-D):
        names = tuple(range(D))+free
        table = {}
        for f,x,y in eq:
            if table.setdefault((f,names[x]),names[y]) != names[y]:
                break
        else:
            return True
    return False


def merge_exists(rows,D):
    """Search by assigning colors to unassigned states. Any equal
    source colors force the corresponding target colors to agree."""
    N = len(rows)
    todo = [list(range(D+1))+[0]*(N-D-1)]
    while todo:
        colors = todo.pop()
        groups = {}
        for s in range(N):
            if s and not colors[s]:
                continue
            for a,d in rows[s]:
                groups.setdefault((colors[s],a),[]).append(d)
        changes = []
        for targets in groups.values():
            seen = {colors[v] for v in targets if v==0 or colors[v]}
            if len(seen)>1:
                break
            if seen:
                c = next(iter(seen))
                for v in targets:
                    if v and not colors[v]:
                        if not c:
                            break
                        changes.append((v,c))
                else:
                    continue
                break
        else:
            if changes:
                v,c=changes[0]
                colors[v]=c
                todo.append(colors)
                continue
            v = next((j for j in range(1,N) if not colors[j]),None)
            if v is None:
                return True
            for c in range(1,D+1):
                child = colors.copy()
                child[v] = c
                todo.append(child)
    return False


def verify(rows,colors):
    assert colors[0]==0 and 0 not in colors[1:]
    table = {}
    for s,row in enumerate(rows):
        for a,d in row:
            assert table.setdefault((colors[s],a),colors[d]) == colors[d]


def case(D,eq,F):
    k,N,A,start,ac,q0,*data = automaton(D,eq,F)
    assert (k,start,ac,q0)==(D+1,D,1,0)
    triples = list(zip(*[iter(data)]*3))
    assert triples==sorted(triples)
    rows=[[] for _ in range(N)]
    reset = A-1-N
    for s,l,v in triples:
        rows[s].append((l,v))
    for s,row in enumerate(rows):
        assert row[-2:] == [(reset,0),(reset+s+1,(s+1)%N)]
    answer = merge_exists(rows,D)
    assert answer==solvable(D,eq)
    colors=list(range(D+1))+[1]*D+[D+1]*D+[1]*(2*len(eq))
    verify(rows,colors)
    assert rows[2*D+1][0]==(0,1)
    rows[2*D+1][0]=(0,2)
    verify(rows,[2 if v==D+1 else v for v in colors])
    return answer


for D,S,F in ((2,2,1),(2,3,1),(2,3,2),(3,3,1)):
    choices = list(product(range(F),range(S),range(S)))
    good = bad = 0
    for eq in product(choices,repeat=S):
        if len({f for f,_,_ in eq}) != F:
            continue
        if case(D,eq,F):
            good += 1
        else:
            bad += 1
    print(f"D={D} S={S} functions={F}: optimum {D+1} on {good}, optimum {D+2} on {bad}")
    assert good and bad
print("All one-word changes admit the lower target. All original tables admit one extra state.")
