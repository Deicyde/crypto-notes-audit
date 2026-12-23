"""Third count on the 64-sheet surface. Work on x*y != 0 and extend to the axes."""
from collections import Counter
from itertools import product
from math import comb
from fractions import Fraction

if not __debug__:
    raise RuntimeError('Run without Python optimization.')

# P[j] is the coefficient row of z^j after G(z) -> G(z+1).
P = [sum((comb(i,j) % 2) << i for i in range(j,64)) for j in range(64)]


def dimension(allowed,equations):
    """Bit j marks a coefficient of G. Eliminate forbidden coefficients first."""
    rows = [row & allowed for row in equations]
    count = allowed.bit_count()
    while any(rows):
        pivot = next(row for row in rows if row)
        bit = pivot & -pivot
        rows = [row ^ pivot if row & bit else row for row in rows]
        count -= 1
    return count


def audit(d):
    histogram = Counter()
    origin = 0
    for a,b in product(range(63),repeat=2):
        allowed = 0
        equations = []
        read_origin = []
        for i in range(64):
            x,y = (a-8*i)%63,(b-i)%63
            # The interior row and the column on the axis x=0.
            if x<=d and (x!=0 or y<=d):
                allowed |= 1 << i
            # The interior column and the row on the axis y=0.
            if y>d or (y==0 and x>d):
                equations.append(P[i])
            # Both extensions must agree on the entire origin fibre.
            if x==y==0:
                equations.append(P[i] ^ (1<<i))
                read_origin.append(1<<i)
        n = dimension(allowed,equations)
        histogram[n] += 1
        origin += n - dimension(allowed,equations+read_origin)
    total = sum(n*count for n,count in histogram.items())
    assert sum(histogram.values())==63**2
    print(f'd={d}: (dimension, multiplicity) = {sorted(histogram.items())}')
    print(f'  total={total}, origin rank={origin}')
    return total,origin


assert audit(6)==(784,49)
assert audit(7)==(1297,64)
dimension16,origin16 = audit(16)
assert (dimension16,origin16)==(12489,64)
bound = Fraction(dimension16,64)
assert bound == Fraction('195.140625') and 6*bound == Fraction('1170.84375')
print('Original congruence chain over F_64: 1 <= limit <=',bound)
print('Prime-field coordinates then extension: 6 <= limit <=',6*bound)
