"""Enumerate a one-stage check. The second coordinate of the line is t."""
from itertools import product


def multiply(a, b, poly):
    q = 1 << (poly.bit_length() - 1)
    out = 0
    while b:
        if b & 1:
            out ^= a
        a = a << 1
        if a & q:
            a ^= poly
        b >>= 1
    return out


def run(q, poly):
    field = range(q)
    for a in range(1, q):
        assert {multiply(a, b, poly) for b in field} == set(field)
    affine = {tuple(multiply(a, t, poly) ^ b for t in field)
              for a, b in product(field, repeat=2)}
    assert len(affine) == q * q
    # For q = 4 enumerate every table. For q = 16 include every affine
    # table and every table with outputs in the two-element subfield.
    tables = set(product(field if q == 4 else (0, 1), repeat=q)) | affine
    passes_step = [g for g in tables if g[0] ^ g[1] == 1]
    passes_degree = [g for g in passes_step if g in affine]
    assert len(passes_degree) == q
    wire = tuple(field)
    spike = tuple(int(x == 1) for x in field)
    assert wire in passes_degree and spike in passes_step and spike not in affine
    # The true first polynomial is zero everywhere on the sampled line.
    hits = lambda g: sum(v == 0 for v in g)
    assert min(map(hits, passes_degree)) == max(map(hits, passes_degree)) == hits(wire) == 1
    assert max(map(hits, passes_step)) == hits(spike) == q - 1
    print("q", q, "tables", len(tables), "consistent", len(passes_step),
          "also affine", len(passes_degree), "max accepting scalars with degree test", hits(wire),
          "without", hits(spike))


if __name__ == "__main__":
    run(4, 0b111)
    run(16, 0b10011)
