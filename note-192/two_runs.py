"""Direct checks of the two-run test, with no special-purpose libraries."""

from itertools import product
from math import isqrt


def words(length):
    return (''.join(chars) for chars in product('ab', repeat=length))


def suffix(r, x):
    run = 'a' * r
    return 'b' + x + 'b' + run, 'b' + run + 'b' + x


def primes(count):
    result = []
    candidate = 2
    while len(result) < count:
        if all(candidate % d for d in range(2, isqrt(candidate) + 1)):
            result.append(candidate)
        candidate += 1
    return result


def main():
    if not __debug__:
        raise SystemExit("Run without Python optimization flags")
    trials = 0
    feasible = 0
    for r in range(17):
        for k in range(15):
            solutions = []
            for x in words(k):
                left, right = suffix(r, x)
                assert len(left) == len(right)
                if left == right:
                    solutions.append(x)
                trials += 1
            t, remainder = divmod(k+1, r+1)
            expected = [] if remainder else [('a'*r+'b')*(t-1)+'a'*r]
            assert solutions == expected
            feasible += bool(solutions)
    print(f"{trials} binary substitutions over 255 length pairs, {feasible} feasible pairs")
    old = [w for k in range(4) for w in words(k)]
    joined = 0
    for r in range(7):
        for k in range(6):
            for x in words(k):
                left, right = suffix(r, x)
                for u, v in product(old, repeat=2):
                    assert (u + left == v + right) == (u == v and left == right)
                    joined += 1
    print(f"{joined} pairs of prefixed tests checked, including unequal prefix lengths")
    pp = primes(128)
    for i, source in enumerate(pp):
        for j, query in enumerate(pp):
            assert (source % query == 0) == (i == j)
            if i == j:
                left, right = suffix(query-1, 'a'*(source-1))
                assert left == right
    print("16384 prime pairs, all 128 diagonal witnesses and no off-diagonal divisibility")


if __name__ == '__main__':
    main()
