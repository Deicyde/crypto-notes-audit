"""Three-label version. Use the same independent finite cost routine as check.py."""
from itertools import product
from math import prod
from pathlib import Path
from runpy import run_path
checks = run_path(str(Path(__file__).with_name('check.py')))
L, joint, brute = (checks[key] for key in ('L', 'joint', 'brute_two_round'))


def three(A, B, m):
    h = min(A, B)
    first = B <= A
    rows, width = (A-1, B) if first else (A, B-1)
    G = rows*width
    values = [m+1] + [2]*G + [m+1]*(L(m, h)-1)
    points = list(product(*(range(n) for n in values)))
    left = [[0]*len(points) for _ in range(3)]
    right = [[0]*len(points) for _ in range(3)]
    certs = [dict() for _ in range(3)]
    outputs = []
    for ix, x in enumerate(points):
        data = [range(1 + i*width, 1 + (i+1)*width) for i in range(rows)]
        ones = [next((j for j in block if x[j]), None) for block in data]
        z = ones.count(None)
        f, s = int(not z), int(x[0] == 0)
        j, seen = 0, []
        for level in range(h):
            read = 0 if level == 0 else G+j
            seen.append(read)
            if x[read] == 0:
                break
            j = m*j+x[read]
        p = int(x[seen[-1]] != 0)
        if first:
            a, b = [s*f, 1-p, 1], [1, z+1-s, p]
            witnesses = [[0]+ones, seen, []]
        else:
            a, b = [p, int(f or not s), 1], [1, 1-p, s*z]
            witnesses = [seen, [0] if not s else ones, []]
        k = next(i for i, v in enumerate(a) if v)
        assert k == max(i for i, v in enumerate(b) if v)
        outputs.append(k)
        for i in range(3):
            left[i][ix] = a[i]
            right[i][ix] = b[i]
            if a[i]:
                reads = tuple(witnesses[i])
                assert len(reads) <= A
                certs[i].setdefault(reads, set()).add(tuple(x[j] for j in reads))
    for i, cert in enumerate(certs):
        for ix, x in enumerate(points):
            if not left[i][ix]:
                assert not any(tuple(x[j] for j in r) in matches for r, matches in cert.items())
    for table in right:
        for j in range(len(values)):
            stride = prod(values[j+1:])
            for ix, x in enumerate(points):
                if x[j]:
                    table[ix] -= table[ix-x[j]*stride]
        assert all(sum(t != 0 for t in x) <= B for x, v in zip(points, table) if v)
    one, two, sets = brute(values, points, outputs)
    assert (one, two) == (joint(m,h,G,1),joint(m,h,G,2))
    print(f"three labels A={A} B={B} m={m} inputs={len(points)} first_batches={sets} Q1={one} Q2={two}")


if __name__ == '__main__':
    for params in [(2,2,4), (2,3,3), (3,2,3), (3,3,2)]:
        three(*params)
