"""Shortest cycles through an edge, computed from cosets rather than relations."""
from collections import deque
from itertools import product

def formula(q, special):
    if special:
        return (q-1)**2*((q-2)*(q-3)+(q-1))
    return (q-1)**2*(q-2)

def check(q, special):
    # GF(4) and GF(16) as subfields of GF(2^16), with y already conjugated.
    def mul(a,b):
        total=0
        while b:
            if b&1:
                total ^= a
            a <<= 1
            if a&q:
                a ^= q|3
            b >>= 1
        return total

    edges=[]
    adj={}
    for x,y,z,w in product(range(q),range(q),range(q),range(q if special else 1)):
        a=(0,y,z,w)
        b=(1,x,z^mul(x,y),w^mul(mul(x,x),y) if special else 0)
        edges.append((a,b))
        adj.setdefault(a,set()).add(b)
        adj.setdefault(b,set()).add(a)
    assert all(len(a)==q for a in adj.values())
    # Remove each chosen edge. Find and count shortest alternate paths.
    sample=edges if q==4 else edges[:1]
    for source,target in sample:
        adj[source].remove(target)
        adj[target].remove(source)
        queue=deque([source])
        distance={source:0}
        ways={source:1}
        while queue:
            a=queue.popleft()
            if a==target:
                break
            for b in adj[a]:
                d=distance[a]+1
                if b not in distance:
                    distance[b]=d
                    ways[b]=0
                    queue.append(b)
                if distance[b]==d:
                    ways[b]+=ways[a]
        assert distance[target]+1 == (8 if special else 6)
        assert ways[target]==formula(q,special)
        adj[source].add(target)
        adj[target].add(source)
    print(q,"girth",distance[target]+1,"cycles per edge",ways[target],
          "edges checked",len(sample),"of",len(edges))

for q in (4,16):
    for special in (False,True):
        check(q,special)
for special in (False,True):
    print("formula only:",65536,"girth",8 if special else 6,
          "cycles per edge",formula(65536,special))
