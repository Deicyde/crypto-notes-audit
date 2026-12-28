"""Exact checks on the triangulated pieces and the binary matrix of Note 195."""
from collections import Counter
from itertools import permutations, product
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from graph import coordinates


def omit(seq, i):
    return seq[:i]+seq[i+1:]


def piece(ids):
    # 5 hub vertices, 12 legs, 4 vertices per distinct cuff.
    # Keep the upstream order of increasing heights within each simplex.
    hub = tuple(range(5))
    cells = [(j, omit(hub, j+3), (-1)**j, 3) for j in range(2)]
    for i, label in enumerate(ids):
        leg = (omit(hub, i)+tuple(5+4*i+j for j in range(4))+
               tuple(17+4*label+j for j in range(4)))
        for t, j in product(range(8), range(3)):
            cells.append((2*t+(2 if j == 1 else 3), omit(leg[t:t+5], j+1),
                          -(-1)**(i+t+j), (1,3,2)[j]))
    cells.sort(key=lambda item: item[0])
    assert len(set(c[1] for c in cells)) == len(cells) == 74
    # Pivot every column but the first on a distinct inner triangle.
    faces, pivots, total = set(), set(), Counter()
    for k, (_, cell, sign, enter) in enumerate(cells):
        assert tuple(sorted(set(cell))) == cell
        for j in range(4):
            face = omit(cell, j)
            assert face not in pivots
            faces.add(face)
            total[face] += sign*(-1)**j
        if k:
            pivot = omit(cell, enter)
            assert pivot[0] < 17
            pivots.add(pivot)
    expected = Counter()
    for i, label in enumerate(ids):
        cuff = tuple(17+4*label+j for j in range(4))
        for j in range(4):
            expected[omit(cuff,j)] += (-1)**(i+j)
    assert len(pivots) == 73
    assert all(total[t] == expected[t] for t in faces | set(expected))
    print(''.join(map(str,ids)), 'triangles',len(faces),'unit pivots',len(pivots),
          'residual support',sum(int(v!=0) for v in total.values()),
          'largest coefficient',max(map(abs,total.values())))


def lift():
    table = coordinates()  # 6 output bit masks per evaluation point
    # A matching of multiplication blocks. Each has an invertible binary
    # coefficient, hence a permutation of six supported positions.
    assigned, chosen = set(), {}
    for axis, z, k in product('XY',range(64),range(17)):
        if axis == 'Y':
            a, b = z, 1+((z-1+k)%63 if z else k)
            t = b
        else:
            a, b = 1+((z-1-17-k)%63 if z else k), z
            t = a
        assert (a,b) not in assigned
        assigned.add((a,b))
        perm = next(perm for perm in permutations(range(6)) if
                    all(table[t][i] >> (6*k+j) & 1 for i,j in enumerate(perm)))
        for i,j in enumerate(perm):
            chosen[a,b,i] = (axis,z,k,j)
    assert len(set(chosen.values())) == len(chosen) == 13056
    matched = set()
    count = 0
    for a,b,i in product(range(64),range(64),range(6)):
        constant = [0]*6
        for axis,z,t in [('X',b,a),('Y',a,b)]:
            row = table[t][i]
            while row:
                idx = row.bit_length()-1
                row ^= 1 << idx
                k,j = divmod(idx,6)
                target = int(chosen.get((a,b,i)) == (axis,z,k,j))
                residue = -1 if axis == 'X' and not k else 1
                coeff = residue+8*((2*(target-residue))%3)
                assert coeff%2 == 1 and coeff%3 == target
                if target:
                    matched.add((axis,z,k,j))
                if k == 0:
                    constant[j] += coeff
                count += 1
        assert all(v%8 == 0 for v in constant)
    assert matched == set(chosen.values())
    print('binary lift: 24576 rows,',len(matched),'columns,',count,'supported entries')
    print('mod 3: one matched permutation block per column, distinct rows')
    print('mod 8: six independent constant vectors killed in every row')


if __name__ == '__main__':
    assert __debug__
    for labels in [(0,1,2),(0,0,1),(0,1,0),(0,1,1),(0,0,0)]:
        piece(labels)
    lift()
