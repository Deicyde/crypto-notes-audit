"""Finite check of Edge.result_eq, using linear forms in independent data bits."""
from functools import reduce
from itertools import product
from operator import xor


def total(values):
    return reduce(xor, values, 0)


def check(q, m):
    # Fin m → Bool has size K. Its addition and subtraction are both XOR.
    K = 1 << m
    assert q < K
    positions, lanes = range(K), range(q+1)  # lane 0 is none, lane l+1 is some l
    keys = range(q)
    bit_count = 0

    def bit():
        nonlocal bit_count
        bit_count += 1
        return 1 << (bit_count-1)

    # Coefficient bitsets, not integer values. At fixed shifts, every
    # operation on these data bits is linear over F₂.
    source = [bit() for _ in positions]
    zeros = [0 for _ in positions]
    noise = [[0 if p == 0 else bit() for p in positions] for _ in keys]
    pads = [[[[bit() for _ in positions] for _ in lanes] for _ in keys] for _ in range(2)]
    data_bits = bit_count
    extra = bit()  # for the diagnostic variant only

    def compute(s, t, split):
        rows = [[source] + [zeros]*q, [zeros] + noise]
        for l in keys:
            for half in range(2):
                shift = (0 if half else s[l]) ^ t[l]
                rounds = []
                for j in lanes:
                    js = [a for a in lanes if a != j] if j == l+1 else [j]
                    row = []
                    for p in positions:
                        mask = total(pads[half][l][a][p] for a in js)
                        if split and half == 0 and l == q-1 and j == 0 and p == total(t):
                            # Break just the direct occurrence of the unindexed
                            # lane's pad at the destination in the final round.
                            mask = extra
                        row.append(rows[half][j][p ^ shift] ^ mask)
                    rounds.append(row)
                rows[half] = rounds
        return [total(rows[0][j][p] ^ rows[1][j][p] for j in lanes) for p in positions]

    count = 0
    for path in product(positions, repeat=2*q):
        s, t = path[:q], path[q:]
        S, T = total(s), total(t)
        predicted = [source[S ^ p ^ T] ^ total(N[p ^ T] for N in noise) for p in positions]
        assert compute(s, t, False) == predicted
        assert predicted[T] == source[S]
        broken = compute(s, t, True)
        assert broken[T] ^ source[S] == pads[0][-1][0][T] ^ extra != 0
        assert all(broken[p] == predicted[p] for p in positions if p != T)
        count += 1
    print(f'q={q}, m={m}, independent bits={data_bits}, share assignments={count}')
    print(f'  correct full rows={count}, unequal target forms after splitting one pad use={count}')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check(1, 1)
    check(3, 2)
