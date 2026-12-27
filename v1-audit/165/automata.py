"""Check exactly the two-state family from Automata.md for small alphabets."""
from itertools import product
if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def check(m):
    words = [1,2,m,0,2,0,2]
    for i in range(m):
        words.extend([i % 2,i,i % 2])
    assert all(0 <= word < len(words) for word in words)
    k,n,letters,start,size = words[:5]
    assert k == 1 and n == 2 and letters == m and start == 0
    accepting = words[5:5+size]
    assert [q for q in accepting if q >= n] == [2]
    listed = words[5+size:]
    assert len(listed) == 3*m
    known = {}
    for i in range(0,len(listed),3):
        s,a,t = listed[i:i+3]
        assert s < n and t < n and a < m and (s,a) not in known
        known[s,a] = t
    absent = [(s,a) for s in range(n) for a in range(m) if (s,a) not in known]
    assert len(absent) == m
    successes = 0
    for targets in product(range(n),repeat=len(absent)):
        edges = {**known,**dict(zip(absent,targets))}
        reached = {start}
        while True:
            extra = {edges[s,a] for s in reached for a in range(m)} - reached
            if not extra:
                break
            reached |= extra
        # A one-state DFA accepts all words or none. Every reachable state
        # is visited by some finite word, including the empty word at start.
        successes += len({s in accepting for s in reached}) == 1
    assert successes == 2 ** ((m+1)//2)
    return successes, 2**len(absent)


for m in range(2,11):
    yes,total = check(m)
    print(f"m={m}: {yes}/{total} completions admit one state, strict validity rejects")
