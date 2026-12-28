"""Replay the legal instances and XOR comparisons on the pinned evaluator."""
from pathlib import Path
from functools import reduce
import hashlib
import importlib.util
import operator
import sys

if not __debug__:
    raise RuntimeError("Use assertions")
sys.dont_write_bytecode = True
note = Path(sys.argv[1]) / "notes/000168-unique-sink-query-lower-bound"
path = note / "code/cube.py"
assert hashlib.sha256(path.read_bytes()).hexdigest() == (
    "c9b71c9996386065af49f87c35fb6db81271a03e836112328420de15f6e85285")
spec = importlib.util.spec_from_file_location("cube", path)
cube = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cube)
position = (note / "lean/UniqueSink/UniqueSinks.lean").read_text().splitlines()[167:170]
assert "\n".join(position) in Path(__file__).with_name("Coherent.lean").read_text()


def vector(n, ones):
    return tuple(int(i in ones) for i in range(n))


def check(P, h):
    level, b, t = 1, 16*h, 2*P
    n = 4*P*b
    allbits = set(range(n))
    groups = [set(range(i*b, (i+1)*b)) for i in range(4*P)]
    root = groups[0]
    X = set(range(b, b+h))
    Y = [set(range(b+i*h, b+(i+1)*h)) for i in range(1, 4)]
    Yall = set.union(*Y)
    v, u = X, set(range(h))

    def fresh():
        instance = cube.Instance(level, n, h)
        put(instance, (), groups, set())
        return instance

    def put(instance, name, blocks, ones):
        coords = sorted(set.union(*blocks))
        assert len(coords) == sum(map(len, blocks)) == n-b*sum(name)
        assert all(len(z) == b for z in blocks)
        local = {x: j for j, x in enumerate(coords)}
        instance.phases[name] = cube.Phase(
            [int(i in ones) for i in coords],
            [[local[i] for i in sorted(z)] for z in blocks],
            cube.Instance(0, len(coords), h, seed=str(name)))

    def printed(instance, address):
        run = cube.Run(instance, vector(n, address))
        outgoing = {i for i, bit in enumerate(run.target) if bit != (i in address)}
        # First bit of write t+3, with histories complemented and zero padded.
        flag = int(run.history.ljust(2*(t+3), "1")[2*(t+2)] == "0")
        return run, outgoing, flag

    def quartet(tail, pins, errors, terminal):
        # Allocate the first t-1 passes, then one phase ending at the cutoff.
        blocks = [set() for _ in groups]
        blocks[0] = root
        for idx, marked in pins.items():
            blocks[idx-1] |= marked
        spare = iter(sorted(allbits - set.union(*blocks)))
        for block in blocks:
            block.update(next(spare) for _ in range(b-len(block)))
        instance = fresh()
        for j in range(1, t):
            put(instance, (1,)*j, blocks[j:], v if j < t-1 else v ^ errors)
        run, outgoing, flag = printed(instance, v)
        ordinary = t-1+len(tail)-1
        assert run.history == "01"*(t-1) + "00"*(len(tail)-2) + "010"
        last = set.union(*blocks[ordinary:]) if ordinary < len(blocks) else set()
        assert int(len(v & last) >= h) == int(tail[-1])
        assert outgoing == errors | terminal
        hist = "0"*(t-1) + tail
        rank = sum((1 << (n-j-1)) if c == "1" else 1 for j, c in enumerate(hist))
        low = sum(1 << i for i in outgoing)
        assert rank == int(hist.ljust(n, "0"), 2) + hist.count("0")
        return (rank << (2*n)) | (low << n) | low, flag

    records = [
        quartet("01", {t+1: X}, set(), X),
        quartet("101", {t: Yall, t+2: X}, Yall, X),
        quartet("00", {t: X}, set(), set()),
        quartet("11100", {t: Y[0], t+1: Y[1], t+2: Y[2], t+3: X}, Yall, set()),
    ]
    assert reduce(operator.xor, (a for a, _ in records)) == 0
    assert [bit for _, bit in records] == [0, 0, 0, 1]

    # Only phase (2) changes with z. Read u at cost one on the paper oracle.
    N = 12*P+1
    assert N <= 2**((t-3)*(b-h))
    replies = set()
    for z in range(N):
        instance = fresh()
        encoded = set()
        for j in range(2, t-1):
            encoded.update(range(j*b, j*b+h))
            encoded.update(j*b+h+i for i in range(b-h) if z >> ((j-2)*(b-h)+i) & 1)
        put(instance, (2,), groups[2:], encoded)
        _, out, _ = printed(instance, u)
        assert encoded == out - root
        replies.add(frozenset(out))
    assert len(replies) == N

    pairs = 0
    for idx in range(1, 4*P):
        group = groups[idx]
        rest = [a for a in groups[1:] if a != group]
        for j in range(3):
            D = set(sorted(group)[j*(h-1):(j+1)*(h-1)])
            masks = []
            for stop in (t, t+2):
                instance = fresh()
                put(instance, (1,), [group] + rest, v ^ D)
                errors = set().union(*(set(sorted(a)[:h]) for a in rest[:stop-3]))
                put(instance, (1, 1), rest, v ^ errors)
                run, _, flag = printed(instance, v)
                assert run.history == "0101" + "00"*(stop-3) + "010"
                assert flag == int(stop == t+2)
                masks.append(instance)
            # At these addresses the two executions bypass (1,1).
            for w in (v ^ root, v ^ group):
                a, b_run = [printed(instance, w)[0] for instance in masks]
                assert a.output == b_run.output
            pairs += 1
    assert pairs+3 == N-1
    print(f"P={P} h={h} n={n} quartet XOR=0 marker=0001 "
          f"guard pairs={pairs} reference replies={len(replies)}")


for p, h in [(2, 1), (2, 2), (2, 5), (16, 1)]:
    check(p, h)
