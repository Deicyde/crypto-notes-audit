"""Exhaustive bounded check of the copy-and-reverse construction for Note 192."""
from collections import Counter
from itertools import product


def names(pattern):
    return [symbol for symbol in pattern if isinstance(symbol, int)]


def evaluate(pattern, assignment):
    return ''.join(symbol if isinstance(symbol, str) else assignment[symbol]
                   for symbol in pattern)


def rename(pattern, copied):
    return tuple(2 * symbol + (symbol in copied) if isinstance(symbol, int) else symbol
                 for symbol in pattern)


def double(left, right):
    shared = set(names(left)) & set(names(right))
    lhs = rename(left, set()) + rename(right, shared)
    rhs = rename(right, set()) + rename(left, shared)
    return lhs, rhs, sorted(shared)


def check():
    words = [''.join(chars) for n in range(3) for chars in product('ab', repeat=n)]
    patterns = [p for n in range(4) for p in product(('a', 'b', 0, 1), repeat=n)
                if len(names(p)) == len(set(names(p)))]
    original_pairs = list(product(words, repeat=2))
    expanded = solutions = extras = affected = flips = 0
    for left, right in product(patterns, repeat=2):
        lhs, rhs, shared = double(left, right)
        assert Counter(names(lhs)) == Counter(names(rhs))
        assert len(set(names(lhs))) == len(names(lhs))
        original, split, unguarded = set(), set(), set()
        for pair in original_pairs:
            a = evaluate(left, pair)
            b = evaluate(right, pair)
            if a == b:
                original.add(pair)
            # Count both old names even when one is absent. Vary exactly
            # the fresh names that occur, one for each shared old variable.
            for fresh in product(words, repeat=len(shared)):
                assigned = [pair[i // 2] for i in range(4)]
                for i, value in zip(shared, fresh):
                    assigned[2 * i + 1] = value
                expanded += 1
                if evaluate(lhs, assigned) == evaluate(rhs, assigned):
                    unguarded.add(pair)
                    if len(a) == len(b):
                        split.add(pair)
        assert original == split
        solutions += len(original)
        extras += len(unguarded - original)
        affected += bool(unguarded - original)
        flips += bool(unguarded and not original)
    equations = len(patterns) ** 2
    assert (len(patterns), equations, equations * len(original_pairs), expanded,
            solutions, extras, affected, flips) == (
                63, 3969, 194481, 1105293, 11183, 21544, 1506, 440)
    print('Binary patterns of length 0 to 3, old names 0 and 1, word lengths 0 to 2')
    print(f'{len(patterns)} patterns, {equations} ordered equations, all doubles strictly regular')
    print(f'{equations * len(original_pairs)} original assignments, {expanded} expanded assignments')
    print(f'With length check: identical projections, {solutions} original solutions')
    print(f'Without length check: {extras} extra projections on {affected} equations')
    print(f'Without length check: {flips} equations change from no to yes within the tested bounds')
    left, right = (0, 'a'), (0, 'a', 'a')
    lhs, rhs, shared = double(left, right)
    assert shared == [0]
    for word in words:
        assert evaluate(left, [word]) != evaluate(right, [word])
        assert evaluate(lhs, [word, '']) == evaluate(rhs, [word, ''])
    print('Xa = Xaa fails, but XaYaa = XaaYa succeeds with empty Y for all tested X')


if __name__ == '__main__':
    check()
