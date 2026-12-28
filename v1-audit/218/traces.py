"""Exact traces, private vertices and integer minima for two families in Note 218."""
from itertools import product

if not __debug__:
    raise RuntimeError('Enable assertions')


def covers(r):
    # Each digit encodes 00, 01, 10 or 11. Its value below is the pair sum minus one.
    seen = [0] * (r + 1)
    parts = [0] * (2*r + 1)
    for word in product(range(4), repeat=r):
        prefix = 0
        equal = []
        hits = []
        for i, a in enumerate(word):
            digit = a.bit_count()-1
            prefix += digit << i
            if digit:
                equal.append(2*i + int(digit == 1))
            if abs(prefix) == (1 << i):
                hits.append(2*i + int(prefix > 0))
        if prefix == 0:
            hits.append(2*r)
        assert hits == ([equal[0]] if equal else [2*r])
        parts[hits[0]] += 1
        assert (prefix == 0) == (not equal)
        if len(equal) == 1:
            seen[equal[0] // 2] += 1
        if not equal:
            seen[r] += 1
    assert seen == [2**r]*(r + 1)
    assert parts == [2**(2*r-2-i//2) for i in range(2*r)] + [2**r]
    print('r',r,'vertices',4**r,'private per unrestricted row',seen[-1],
          'nonnegative partition sizes',parts)


def weights(left, cap, floor=1, values=()):
    # Increasing absolute values in the interchangeable pairs suffice.
    # A zero or repeated weight already gives two equal subset sums.
    if not left:
        yield values
        return
    for v in range(floor, (cap-left*(left-1)//2)//left + 1):
        yield from weights(left-1, cap-v, v+1, values+(v,))


def minima(r):
    # Check exact traces via signed differences of subset sums.
    last_limit = 2**r - 1
    upper_limit = 3*2**(r-1) - 1
    last = high = tested_last = tested_high = 0
    for w in weights(r,last_limit):
        tested_last += 1
        sums = {sum(x) for x in product(*[(0,v) for v in w])}
        if len(sums) == 2**r:
            assert sum(w) == last_limit
            last += 1
    for w in weights(r-1,upper_limit-2):
        sums = {sum(x) for x in product(*[(0,v) for v in w])}
        # With a repeated sum we would hit another assignment of the
        # earlier pairs even at the designated final 11.
        if len(sums) != 2**(r-1):
            continue
        # The two coefficients of the last pair need not be equal.
        # Any of a, b or a+b could be lost by changing the last 11.
        budget = upper_limit-sum(w)
        good = [v for v in range(1,budget) if all(x+v not in sums for x in sums)]
        for i,a in enumerate(good):
            for b in good[i:]:
                if a+b > budget:
                    break
                tested_high += 1
                if all(x+a+b not in sums for x in sums):
                    assert sum(w)+a+b == upper_limit
                    high += 1
    assert last and high
    print('r',r,'integer normal minimum L1',2*last_limit,'last 11 minimum RHS',upper_limit,
          'candidates after pruning',tested_last,tested_high,'attainers',last,high)


for r in range(1,9):
    covers(r)
for r in range(1,7):
    minima(r)
