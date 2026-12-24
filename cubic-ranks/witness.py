"""Print both biadjacency lists and verify the first distinguishing radius."""
from collections import Counter
from pathlib import Path
from splice import block,signatures


def sizes(pair, r):
    hist=Counter()
    for ball, count in signatures(pair,r,False).items():
        hist[len(ball)]+=count
    return hist


def listing(pair):
    # Sort by template tuples. Label the two sides separately, from zero.
    g, color = pair
    left, right = [sorted(v for v in g if color[v]==a) for a in (0,1)]
    assert len(left)==len(right)==588
    index = {v:i for i,v in enumerate(right)}
    rows = [sorted(index[v] for v in g[u]) for u in left]
    assert Counter(v for row in rows for v in row)=={i:3 for i in range(588)}
    return [' '.join(map(str,row)) for row in rows]


A,B=block(1),block(2)
data=['Graph A']+listing(A)+['Graph B']+listing(B)
assert Path('tables.txt').read_text().splitlines()==data
assert signatures(A,5,False)==signatures(B,5,False)
a,b=sizes(A,6),sizes(B,6)
assert a[66]-b[66]==16 and a[64]-b[64]==-8
print("Both listings verified. Orders 1176, edges 1764, every degree 3.")
print("At radius 5 the full colored rooted ball counts agree.")
for size in (64,66):
    print(f"At radius 6, balls of order {size}: A={a[size]}, B={b[size]}.")
