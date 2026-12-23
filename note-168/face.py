"""Reproduce a Holt--Klee obstruction at the query theorem's actual dimensions.

Usage: python3 -B face.py /path/to/crypto-notes
Use --quick for a smaller diagnostic run, without the theorem parameter claim.
Only standard-library modules and the pinned note's cube.py and check.py are used.
"""
from array import array
from argparse import ArgumentParser
from decimal import Decimal, localcontext, ROUND_CEILING
from hashlib import sha256
from itertools import product, combinations
from pathlib import Path
from types import SimpleNamespace
import importlib.util
import random
import sys

sys.dont_write_bytecode = True
NAMES = ((), (1,), (2,))


def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


def parameters(t):
    n = 1 << t
    q = 1 << (t*t)
    # Decimal.ln is correctly rounded. The two adjacent representable values
    # bracket the true log, and here both give the same integer ceiling.
    with localcontext() as ctx:
        ctx.prec = 70
        v = Decimal(n**3 * (2*q+1)**2).ln()
        h_lo = int((v.next_minus()*4).to_integral_value(rounding=ROUND_CEILING))
        h_hi = int((v.next_plus()*4).to_integral_value(rounding=ROUND_CEILING))
        assert h_lo == h_hi
    h = h_lo
    if n < 4*h:
        return n, h, -1  # Ineligible. The exact negative level is unused.
    level = ((n // (4*h)).bit_length()-1)//8
    assert 4*h * 2**(8*level) <= n < 4*h * 2**(8*(level+1))
    return n, h, level


def cached_phase(instance, name):
    # Preserve every entry, its order, and its random seed. Run itself is
    # untouched. This replaces lists of Python objects by compact sequences.
    phase = instance.phase(name)
    phase.decoy.string = bytes(phase.decoy.string)
    compact = phase._replace(string=bytes(phase.string),
                             blocks=[array('I', block) for block in phase.blocks])
    instance.phases[name] = compact
    return compact


def project_secrets(instance, name, alive):
    """Pull phase-local indices back to the original cube coordinates."""
    phase = cached_phase(instance, name)
    size = instance.dimension
    b = instance.block_lengths[instance.level]
    assert len(phase.string) == len(alive)
    assert len(phase.blocks) * b == len(alive)
    block_id, y = bytearray(size), bytearray(size)
    for j, block in enumerate(phase.blocks, 1):
        assert len(block) == b
        for i in block:
            p = alive[i]
            assert not block_id[p]
            block_id[p] = j
            y[p] = phase.string[i]
    return block_id, y


def build(instance):
    """Construct one fixed complement of x,y,z from three actual phases."""
    m, h = instance.dimension, instance.h
    k = m // instance.block_lengths[instance.level]
    B, b = project_secrets(instance, (), range(m))
    C, c = project_secrets(instance, (1,), array('I', (i for i, j in enumerate(B) if j > 1)))
    D, d = project_secrets(instance, (2,), array('I', (i for i, j in enumerate(B) if j > 2)))
    ids, bits = (B, C, D), (b, c, d)
    assert all(max(row) == k - i for i, row in enumerate(ids))
    x = B.index(1)
    y = next(i for i in range(m) if B[i] == 2 and C[i] == k-2 and b[i] == c[i])
    z = next(i for i in range(m) if B[i] == k and C[i] == k-1 and
             (b[i], c[i], d[i]) == (0, 1, 1))
    free = (x, y, z)
    offsets = tuple(b[i] for i in free)
    print("Free coordinates (zero-based):", free, "B-relative offsets:", offsets)
    for j, row in enumerate(ids):
        print("BCD"[j], "blocks (one-based):", tuple(row[i] or None for i in free),
              "bits:", tuple(bits[j][i] if row[i] else None for i in free))

    # In this list the first three rows must be exactly h-1 wrong on the
    # baseline. The last three merely have to stay light on the whole face.
    controls = ((0, 1), (0, 2), (1, k-2), (0, k), (1, k-1), (2, k-2))
    selected = bytearray(m)
    for j, (phase, block) in enumerate(controls):
        for i, tag in enumerate(ids[phase]):
            if tag == block:
                selected[i] |= 1 << j
    v = bytearray(random.Random("outside").randbytes(m).translate(bytes(i & 1 for i in range(256))))
    for i, mask in enumerate(selected):
        if mask:
            owner = (mask & -mask).bit_length()-1
            v[i] = bits[controls[owner][0]][i]
    for i in free:
        v[i] = b[i]
    for j, (phase, block) in enumerate(controls[:3]):
        wrong = sum(v[i] != bits[phase][i] for i, mask in enumerate(selected) if mask & (1 << j))
        assert wrong <= h-1
        need = h - 1 - wrong
        for i, mask in enumerate(selected):
            if not need:
                break
            if mask == (1 << j) and i not in free:
                assert v[i] == bits[phase][i]
                v[i] ^= 1
                need -= 1
        assert need == 0
    baseline = []
    for j, row in enumerate(ids):
        mismatch = [0] * (k+1)
        for i, tag in enumerate(row):
            if tag:
                mismatch[tag] += v[i] != bits[j][i]
        baseline.append(mismatch)

    light_ranges = [[] for _ in controls]
    other = []
    for flip in product((0, 1), repeat=3):
        for j, row in enumerate(ids):
            counts = baseline[j].copy()
            for i, changed in zip(free, flip):
                if changed and row[i]:
                    counts[row[i]] += 1 if v[i] == bits[j][i] else -1
            for tag in range(1, k-j+1):
                key = (j, tag)
                if key in controls:
                    index = controls.index(key)
                    light_ranges[index].append(counts[tag])
                    if index < 3:
                        assert counts[tag] == h-1+flip[int(index > 0)]
                    else:
                        assert counts[tag] < h
                else:
                    assert counts[tag] >= h
                    other.append(counts[tag])
    print("Control mismatch ranges:", [(min(a), max(a)) for a in light_ranges])
    print("Other blocks: min mismatch", min(other), "over", len(other), "face/block pairs")
    print("Baseline SHA-256:", sha256(v).hexdigest())
    return v, free, offsets


def simulate(cube, instance, v, free, offsets):
    k = instance.dimension // instance.block_lengths[instance.level]
    projected = {}
    for vertex in product((0, 1), repeat=3):
        for i, bit, origin in zip(free, vertex, offsets):
            v[i] = bit ^ origin
        run = cube.Run(instance, v)
        x, y, z = vertex
        expected = (0, 0, x ^ y)
        answer = tuple(run.target[i] ^ origin for i, origin in zip(free, offsets))
        assert answer == expected and not run.witness_sets
        first = (1, k-2+y) if not x else ((2, k-2) if not y else (k,))
        history = ''.join('00'*(j-1)+'01' for j in first)+'0'
        assert run.history == history
        assert set(instance.phases) == set(NAMES)
        projected[vertex] = SimpleNamespace(target=answer, history=run.history,
                                            output=(run.history, answer))
        print(vertex, "->", answer, "first light:", first, flush=True)
        del run
    return projected


def verify(check, runs):
    face = SimpleNamespace(dimension=3)
    check.check_unique_sinks(face, runs)
    check.check_no_cycles(runs)
    assert check.violates_holt_klee(face, runs)
    arrows = {v: {check.flip(v, i) for i in range(3) if runs[v].target[i] != v[i]} for v in runs}
    assert sum(map(len, arrows.values())) == 12
    assert all(v not in arrows[w] for v in runs for w in arrows[v])
    source, = [v for v in runs if len(arrows[v]) == 3]
    sink, = [v for v in runs if not arrows[v]]
    assert source == (1, 1, 1) and sink == (0, 0, 0)

    def paths(v):
        if v == sink:
            yield [v]
        else:
            for w in arrows[v]:
                for path in paths(w):
                    yield [v] + path

    interiors = [set(p[1:-1]) for p in paths(source)]
    cut = {(0, 0, 1), (1, 1, 0)}
    assert all(interior & cut for interior in interiors)
    assert any(a.isdisjoint(b) for a, b in combinations(interiors, 2))
    print("12 consistent edges, 27 faces with unique sinks, acyclic.")
    print("Source 111, sink 000,", len(interiors), "directed paths, cut {001,110}, maximum disjoint = 2.")
    print("Upstream check.violates_holt_klee on projected cube: True")


def main():
    arg = ArgumentParser()
    arg.add_argument("source", type=Path, help="Path to pinned crypto-notes checkout")
    arg.add_argument("--quick", action="store_true")
    arg.add_argument("--seed", type=int, default=1)
    options = arg.parse_args()
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    code = options.source / "notes" / "000168-unique-sink-query-lower-bound" / "code"
    pins = {
        "cube.py": "c9b71c9996386065af49f87c35fb6db81271a03e836112328420de15f6e85285",
        "check.py": "7be75d950b13c4c17710f0f555c86e77b251a3f8b548ff312e7edcf54ddc6eab",
    }
    for filename, digest in pins.items():
        contents = (code / filename).read_bytes().replace(b"\r\n", b"\n")
        assert sha256(contents).hexdigest() == digest, filename
    cube = load_module("cube", code / "cube.py")
    check = load_module("upstream_check", code / "check.py")
    t = next(j for j in range(1, 40) if parameters(j)[2] >= 1)
    n, h, level = parameters(t)
    assert t == 22 and h == 2873 and level == 1
    if options.quick:
        h = 64
        print("Diagnostic only: h=64")
    else:
        print(f"n=2^{t}={n}, Q=2^{t*t}, first eligible power of two")
    P = 16**level
    k, b = 4*P, P*h
    m = k * b
    print(f"L={level}, P={P}, h={h}, k={k}, b={b}, m={m}, seed={options.seed}", flush=True)
    instance = cube.Instance(level, m, h, seed=options.seed)
    assert instance.block_lengths == [h, b]
    v, free, offsets = build(instance)
    runs = simulate(cube, instance, v, free, offsets)
    verify(check, runs)


if __name__ == "__main__":
    main()
