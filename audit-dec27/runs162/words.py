"""All words of length zero through eleven, then every subset of nine selected primes."""
from itertools import product
from math import prod

code = [('set',3,1), ('read',2), ('jump',2,4), ('jump',3,7),
        ('add',1,1,1), ('add',1,1,2), ('jump',3,1), ('store',1,1)]


def run(word, p, program=code):
    store = {}
    cells = set()
    pc = pos = cost = steps = 0
    def addr(a):
        cells.add(a)
        return a % p if p else a
    def get(a):
        return store.get(addr(a), 0)
    while pc < len(program):
        op, i, *args = program[pc]
        pc += 1
        steps += 1
        cost += 1
        assert steps <= 18 * (len(word) + 1)
        if op == 'set':
            store[addr(i)] = args[0]
        elif op == 'read':
            store[addr(i)] = 1 + word[pos] if pos < len(word) else 0
            pos += 1
        elif op == 'jump':
            a = get(i)
            cost += a.bit_length()
            if a > 0:
                pc = args[0]
        elif op in ('add','sub'):
            a, b = map(get, args)
            cost += a.bit_length() + b.bit_length()
            store[addr(i)] = a + b if op == "add" else a - b
        else:
            assert op == 'store'
            a, b = get(i), get(args[0])
            cost += a.bit_length() + b.bit_length()
            store[addr(a)] = b
    assert pos == len(word) + 1
    if program is code:
        assert steps == 5 * len(word) + 5
    return store.get(0, 0), cells, cost


def encode(n):
    return tuple(map(int, bin(n + 1)[3:]))


def value(w):
    return int('1' + ''.join(map(str, w)), 2) - 1


def test(w, moduli):
    v = value(w)
    assert encode(v) == w
    out, cells, cost = run(w, None)
    assert out == 0 and cells == {1, 2, 3, v}
    bad = set()
    for p in moduli:
        out2, cells2, cost2 = run(w, p)
        assert cost2 == cost and cells2 == cells
        assert out2 == (v if v % p == 0 else 0)
        if out2 > 0:
            assert len(set(a % p for a in cells)) == len(cells)
            bad.add(p)
    return bad


if __name__ == '__main__':
    mods = tuple(range(4, 25))
    wrong = count = 0
    for n in range(12):
        for word in product((0, 1), repeat=n):
            wrong += len(test(word, mods))
            count += 1
    print('words', count, 'moduli', len(mods), 'pairs', count * len(mods), 'wrong despite separation', wrong)
    primes = (5, 7, 11, 13, 17, 19, 23, 29, 31)
    for mask in range(2**len(primes)):
        chosen = {p for i, p in enumerate(primes) if mask >> i & 1}
        word = encode(prod(chosen))
        assert test(word, primes + (37, 41, 43, 47)) == chosen
    print('prime subsets', 2**len(primes), 'including empty, with four extra control primes')
