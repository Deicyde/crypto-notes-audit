"""Note 163. Python 3.10+, no dependencies. Test the finite-control branch only."""
from itertools import product


def bits(s):
    return ''.join(f'{ord(ch):08b}' for ch in s)


def body(clauses):
    return ''.join(' '.join(('' if pos else '-') + str(i)
                            for i, pos in enumerate(c, 1)) + ' 0\n' for c in clauses)


def solutions(clauses):
    return [a for a in product([False, True], repeat=3)
            if all(any(b == v for b, v in zip(c, a)) for c in clauses)]


U = list(product([False, True], repeat=3))
# Place the sole changed clause last in each 76-byte block.
U.remove((False, True, True))
U.append((False, True, True))
V = [(True, False, True) if c == (False, True, True) else c for c in U]
assert solutions(U) == [] and solutions(V) == [(True, False, False)]
blocks = [bits(body(c)) for c in (U, V)]
assert len(blocks[0]) == len(blocks[1]) == 76 * 8
prefix = bits("p cnf 3 ")
digits = {bits(str(i)) for i in range(10)}
start = ('prefix', 0)
fallback = ('fallback',)


def advance(q, b):
    # The states carry only a position in a fixed string, up to 7 bits
    # of a digit, or a subset of the two possible repeated block types.
    if q == fallback:
        return fallback
    if q[0] == 'prefix':
        i = q[1]
        if prefix[i] != b:
            return fallback
        return ('header', False, '') if i+1 == len(prefix) else ('prefix', i+1)
    if q[0] == 'header':
        _, nonempty, tail = q
        t = tail+b
        if len(t) < 8:
            return ('header', nonempty, t)
        if t in digits:
            return ('header', True, '')
        if nonempty and t == bits('\n'):
            return ('body', 0, (0, 1))
        return fallback
    if q[0] == 'boundary':
        # A U block must be final. A V block can be followed by either type.
        if q[1] == 0:
            return fallback
        q = ('body', 0, (0, 1))
    _, i, choices = q
    choices = tuple(j for j in choices if blocks[j][i] == b)
    if not choices:
        return fallback
    if i+1 == len(blocks[0]):
        assert len(choices) == 1
        return ('boundary', choices[0])
    return ('body', i+1, choices)


def finish(q):
    if q[0] == 'boundary':
        return q[1]
    return None


def scan(x):
    q = start
    for b in x:
        q = advance(q, b)
    return finish(q)


# Compile the finite control to one fixed RAM program, independent of r.
# At the fallback label the test returns to the harness instead of running
# a general SAT solver. Register 3 stays zero for unconditional branches.
states = [start]
seen = {start}
for q in states:
    for b in '01':
        z = advance(q, b)
        if z not in seen:
            states.append(z)
            seen.add(z)

code = [('const', 1, 1)]
labels = {}
for q in states:
    labels[q] = len(code)
    code += [('read', 2, 0), ('jump', 2, (q, '0')),
             ('sub', 2, 2, 1), ('jump', 2, (q, '1')), ('jump', 3, finish(q))]
    for b in '01':
        labels[(q, b)] = len(code)
        code += [('add', 0, 0, 1), ('jump', 3, advance(q, b))]
for verdict in (0, 1):
    labels[verdict] = len(code)
    code.append(('halt', verdict))
labels[None] = len(code)  # Entry point for the general solver.


def ram(x):
    pc = steps = space = 0
    r = [0]*4
    while True:
        if pc == labels[None]:
            return None, steps, space
        op, a, *args = code[pc]
        if op == 'halt':
            return a, steps, space
        pc += 1
        if op == 'read':
            i = r[args[0]]
            r[a] = int(x[i]) if i < len(x) else 2
        elif op == 'const':
            r[a] = args[0]
        elif op == 'sub':
            r[a] = max(0, r[args[0]] - r[args[1]])
        elif op == 'add':
            r[a] = r[args[0]] + r[args[1]]
        else:
            assert op == 'jump'
            if r[a] == 0:
                pc = labels[args[0]]
        steps += 1
        space = max(space, sum(v != 0 for v in r), max(r).bit_length())
        assert steps <= 6 * (len(x)+1)


print('Solutions per block U, V:', len(solutions(U)), len(solutions(V)))
print('Finite-control states:', len(states))
for repeats in (1, 2, 13, 125, 128, 431):
    pairs, inputs = [], []
    for b, clauses in enumerate((U, V)):
        x = bits(f'p cnf 3 {8*repeats}\n' + body(V * (repeats-1) + clauses))
        n, T = len(x), len(x)+1
        assert n == 8*(9 + len(str(8*repeats)) + 76*repeats)
        assert scan(x) == b
        answer, steps, space = ram(x)
        assert answer == b and steps <= 6*T and space <= max(3, n.bit_length())
        polylog = max(6, n.bit_length())
        assert steps <= (T+1)*polylog and space <= polylog
        pairs.append((n, steps, space))
        inputs.append(x)
    assert pairs[0][0] == pairs[1][0]
    j = next(i for i, (a,b) in enumerate(zip(*inputs)) if a != b)
    assert j == n-69 and n.bit_length()-1 <= j.bit_length() <= n.bit_length()
    assert all(j.bit_length() <= s <= n.bit_length() for _,_,s in pairs)
    if repeats & (repeats-1) == 0:
        assert n.bit_length() == j.bit_length()
    if repeats == 431:
        assert j.bit_length()+1 == n.bit_length()
    print(f'r={repeats} n={n} first change={j} RAM lower={j.bit_length()}',
          f'TM time={T} space=0 RAM (time,space) no,yes:',
          pairs[0][1:], pairs[1][1:])
for bad in ['', prefix, bits('p cnf 3 16\n') + blocks[0] + blocks[1],
            bits('p cnf 3 8\n') + blocks[0][:-1]]:
    assert scan(bad) is None and ram(bad)[0] is None
print('All 4 controls take the fallback branch.')
