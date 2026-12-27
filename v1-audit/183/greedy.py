"""Verify the finite ingredients of the 60,687-batch bound. Python 3.10+."""
from collections import defaultdict
from itertools import combinations, product
from math import comb

if not __debug__:
    raise SystemExit("Assertions are required.")

q = 256
m = 5
count = q**m - 1
assert q**(m-1) <= count < q**m
assert 2**m * q**(m//4) == 8192
mean_twice = m * (q*q-1)//3
assert mean_twice == 109225


def kept(sq):
    # |sq - mu*m| >= 5/8
    return 4 * abs(2*sq - mean_twice) >= 5


def distance(x, y):
    return sum((i-j)**2 for i, j in zip(x, y, strict=True))


# A meet-in-the-middle search supplies two different tails at every gap.
by_sum = defaultdict(list)
for a in range(234):
    for b in range(a, 234):
        by_sum[a*a + b*b].append((a,b))


def tails(d):
    goal = 54612 - d*d
    w = next(u+v for k in by_sum if goal-k in by_sum
             for u in by_sum[k] for v in by_sum[goal-k] if len(set(u+v)) > 1)
    ret = (tuple(sorted(w)), tuple(sorted(w, reverse=True)))
    assert ret[0] != ret[1]
    for t in ret:
        assert sum(x*x for x in t) == goal
        assert 0 <= min(t) <= max(t) <= 233
    return ret


bank = {d: tails(d) for d in range(2, 234)}
print('Gap 2:', bank[2], 'gap 233:', bank[233])
print('All 232 gaps have two different tails.')
# Translation of both first digits has no effect on squared distances.
# Reflect coordinates to all sixteen corners, and check both alternatives.
for corner in product((0, 255), repeat=4):
    for d, options in bank.items():
        x, y = (0,) + corner, (d,) + corner
        assert sum(u != v for u,v in zip(x,y)) == 1
        pairs = []
        for option in options:
            z = tuple(abs(c-a) for c,a in zip(corner,option))
            u, v = (d,) + z, (0,) + z
            assert tuple(map(sum,zip(x,u))) == tuple(map(sum,zip(y,v)))
            assert distance(x,u) == distance(y,v) == 54612
            assert not kept(distance(x,u))
            assert kept(distance(x,v)) and kept(distance(y,u))
            assert all((s+t >= 277 if s else s+t <= 233) for s,t in zip(corner,z))
            pairs.append({u,v})
        assert pairs[0].isdisjoint(pairs[1])
# The first-coordinate sum and gap identify the unordered anchor pair.
keys = {(a+b,b-a) for a,b in combinations(range(234),2) if b-a >= 2}
assert len(keys) == comb(234,2)-233
print('Verified all 7,424 corner, gap and tail choices and all first-coordinate keys.')


def collisions(n):
    k, r = divmod(n, 7)
    return (7-r)*comb(k,2) + r*comb(k+1,2)


assert (collisions(233),collisions(234)) == (3762,3795)
print('Minimum from 15 intact lines and one possibly shortened line:',
      15*collisions(234)+collisions(233))
