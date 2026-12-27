"""Finite checks for the pure formula constructions of Appendix B. Python 3.10+."""
from itertools import product
from collections import Counter
from fractions import Fraction

# q=3, three binary coordinates. Sets represented by bit masks.
C = [x for x in range(8) if not x.bit_count() % 2]
assert len(C) == 4 and min((x^y).bit_count() for x in C for y in C if x!=y) == 2
# Identity permutation. General trials for the selector a_i, including empty.
def trials(strict):
    masks = [u for u in range(8) if not u or u.bit_count() >= 1 + int(strict)]
    count = missed = 0
    for y,T,H in product(C,product(C,repeat=3),product(masks,repeat=3)):
        count += 1
        exact = any(t != y and h for t,h in zip(T,H))
        shared = any((y ^ t) & h for t,h in zip(T,H))
        assert not shared or exact
        missed += bool(exact) != shared
    print('strict' if strict else 'closed', 'assignments', count, 'misses', missed)
    return missed
assert trials(True) == 0 and trials(False) > 0

# Toy code of length 2, extended by four zero coordinates. All three matrices
# are in row-major order, first column at the low bit of each row.
def evaluate(k, data):
    table, selector, word = data
    y = sum(bool(row) << i for i,row in enumerate(word))
    return all(t in (0,3) for t in table) and y in (0,3) and any(
        a and t != y for a,t in zip(selector,table))

def inputs(k):
    return list(product(range(3), range(k), range(k)))

def flip(data, p):
    b,i,j = p
    out = [list(rows) for rows in data]
    out[b][i] ^= 1 << j
    return out

def support(k):
    # For each bit build an accepting input that flips to a rejection.
    for p in inputs(k):
        m,i,j = p
        data = [[0]*k for _ in range(3)]
        data[0][i] = 3
        data[1][i] = 1 << j
        assert evaluate(k, data) and not evaluate(k, flip(data,p))
    return len(inputs(k))

def accepted(k):
    # Two choices of a valid table row, and 2^k choices of a selector row.
    # To avoid acceptance, a row that differs must have zero selector.
    return (1+(2**k-1)**2)*((2*2**k)**k-(2**k+1)**k)

short = 0
for x in product(range(4), repeat=6):
    rows = [x[i:i+2] for i in (0,2,4)]
    extended = [list(v)+[0]*4 for v in rows]
    short += evaluate(2,rows)
    assert evaluate(2,rows) == evaluate(6,extended)
assert short == accepted(2)
print('essential bits',support(2),'vs',support(6),'restriction cases',4**6)

# Count accepted completions of all 4096 short inputs. For each 6-bit row
# keep its nonemptiness and the nonemptiness of its first two bits.
hist = Counter((int(bool(a)), int(bool(a&3))) for a in range(64))
total = both = 0
for full_y in (0,3):
    for small_y in range(4):
        states = {(False, False):1}
        for i in range(6):
            nxt = Counter()
            for t, ((a,b),wa), ((y,z),wy) in product((0,3),hist.items(),hist.items()):
                if y != ((full_y>>i)&1) or (i<2 and z != ((small_y>>i)&1)):
                    continue
                for (full,small), times in states.items():
                    new = (full or bool(a and t!=full_y),
                           small or bool(i<2 and b and t!=small_y))
                    nxt[new] += times*wa*wy
            states = nxt
        total += sum(v for (full,_),v in states.items() if full)
        both += states[True,True] if small_y in (0,3) else 0
padded = short << (108-12)
assert total == accepted(6)
assert 0 < both < total < padded
assert both * 2**6 <= padded  # one free toggle in each full table row
print('accept counts full, padded, intersection',total,padded,both)
print('full given padded',Fraction(both,padded))

# Check the per-row mask budget at all possible row occupancies.
for k in range(2,81):
    for d in range(2,k+1):
        assert all(k*min(f,d-1) >= f*(d-1) for f in range(k+1))
print('mask inequality for sizes 2..80 passed')
