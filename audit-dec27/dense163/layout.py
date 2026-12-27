"""Finite controls for the restricted DIMACS reduction in note 163.

Run with python3 -B layout.py. The reference printer builds the whole CNF.
The reader gets only fixed-width SAT₀ input bits, recovers λ from their
count and computes each output byte independently, with no clause table,
prefix cache or access to the printed reference. Its source is the first
formula of an xSAT₀ pair, or a single SAT₀ formula, with λ+1 bits per
literal (positive sign first, then the zero-based index, MSB first).

The finite tests check several lengths and exhaustive truth tables. They
do not prove correctness for unbounded lengths, certify a RAM program or
rebuild the upstream Lean theorem. Calls beyond the output use the RAM
input-read sentinel 2. The formal local reduction needs only valid bits.
"""
from bisect import bisect_right
from collections import Counter
from itertools import product

if not __debug__:
    raise SystemExit("Run without -O so that assertions are active.")


def consistency(base, star):
    # base is the first printed name of a variable's six copies.
    return [(-a, -b, h) for a in range(base, base + 3)
            for b in range(base + 3, base + 6) for h in (star, -star)]


def gadget(a, b, c, z, star):
    return [(a, b, z), (-z, c, star), (-z, c, -star)]


def reference(source):
    m = len(source)
    n = 10 ** len(str(56*m + 4)) - 1
    star = n + 6*m + 1
    clauses = []
    for i, row in enumerate(source):
        a, b, c = [n + 6*(abs(x) - 1) + 3*(x > 0) + p + 1
                   for p, x in enumerate(row)]
        clauses.extend(gadget(a, b, c, star + i + 1, star))
        clauses.extend(consistency(n + 6*i + 1, star))
    low = iter(range(1, n + 1))
    for _ in range(14*m - 1):
        a, b, c, d = (next(low) for _ in range(4))
        clauses.extend([(a, b, c), (a, b, d), (a, c, d)])
    ring = list(low)
    assert len(ring) >= 4
    clauses.extend(zip(ring, ring[1:] + ring[:1], ring[2:] + ring[:2]))
    occurrences = Counter(abs(x) for row in clauses for x in row)
    v = max(occurrences)
    assert len(clauses) == v == n + 7*m + 1
    assert set(occurrences) == set(range(1, v + 1))
    assert min(occurrences.values()) == 2
    assert all(len(set(map(abs, row))) == 3 for row in clauses)
    assert len({tuple(sorted(row)) for row in clauses}) == v
    supports = Counter(frozenset(map(abs, row)) for row in clauses)
    # Nine pairs per variable and one pair per source clause differ on H.
    assert Counter(supports.values()) == {1: v - 20*m, 2: 10*m}
    assert occurrences[star] == 20*m
    assert all(occurrences[x] >= 6 for x in range(n + 1, star))
    assert all(occurrences[x] == 3 for x in range(star + 1, v + 1))
    assert all(occurrences[x] == 3 for x in ring)
    assert all(all(x > 0 for x in row) for row in clauses[21*m:])
    text = f"p cnf {v} {len(clauses)}\n" + "".join(
        f"{a} {b} {c} 0\n" for a, b, c in clauses)
    return text.encode("ascii"), v, len(ring)


def fixed_width(source):
    la = len(source).bit_length() - 1
    assert len(source) == 1 << la
    return bytes(bit for row in source for x in row
                 for bit in [int(x > 0)] +
                 [((abs(x) - 1) >> i) & 1 for i in reversed(range(la))])


class Reader:
    """Local translation of the first formula, using O(λ) bit integers."""

    def __init__(self, bits, paired=False):
        self.bits = bits
        self.la = 0
        while (3 << self.la) * (self.la + 1) * (1 + paired) < len(bits):
            self.la += 1
        self.m = 1 << self.la
        assert len(bits) == 3 * self.m * (self.la + 1) * (1 + paired)
        self.powers = [10]
        while self.powers[-1] - 1 < 56*self.m + 4:
            self.powers.append(10 * self.powers[-1])
        self.n = self.powers[-1] - 1
        self.w = len(self.powers) + 1
        self.star = self.n + 6*self.m + 1
        self.v = self.star + self.m
        self.base = 3*self.w + 5
        self.header = 2*self.w + 8
        self.block = 63*self.w + 153
        self.quartets = 14*self.m - 1
        self.low_end = 4*self.quartets
        self.r = self.n - self.low_end
        self.group_bytes = self.groups(self.quartets)
        # All cyclic filler names are j-digit. A lower decimal boundary
        # above 56m-3 would be within 4 of 56m by minimality of j. From
        # 1000 on both are multiples of 8, yet only 56m is divisible by 7.
        # Neither 10 nor 100 lies this close to a positive multiple of 56.
        assert 10**(self.w - 2) <= self.low_end + 1
        self.cycle_width = 3*(self.w - 1) + 5
        self.length = (self.header + self.block*self.m +
                       self.group_bytes + self.r*self.cycle_width)

    def digits_sum(self, a, b, t):
        # Sum of widths of a+b*i, 0 ≤ i < t. Count crossings of each power of ten.
        return t + sum(max(0, t - (max(0, p - a) + b - 1)//b)
                       for p in self.powers)

    def groups(self, t):
        return 15*t + 2*self.digits_sum(1, 1, 4*t) + self.digits_sum(1, 4, t)

    def wrapped(self, t):
        loops, tail = divmod(t, self.r)
        a = self.low_end + 1
        return loops*self.digits_sum(a, 1, self.r) + self.digits_sum(a, 1, tail)

    def windows(self, t):
        return 5*t + sum(self.wrapped(t + h) - self.wrapped(h) for h in range(3))

    @staticmethod
    def locate(offset, count, prefix):
        lo, hi = 0, count
        while hi - lo > 1:
            mid = (lo + hi)//2
            if prefix(mid) <= offset:
                lo = mid
            else:
                hi = mid
        return lo, offset - prefix(lo)

    def decimal(self, x, pos):
        width = 1 + bisect_right(self.powers, x)
        assert 0 <= pos < width
        return 48 + x // 10**(width - pos - 1) % 10

    def line(self, row, pos):
        for x in row:
            if x < 0:
                if not pos:
                    return 45
                pos -= 1
            w = 1 + bisect_right(self.powers, abs(x))
            if pos < w:
                return self.decimal(abs(x), pos)
            if pos == w:
                return 32
            pos -= w + 1
        return (48, 10)[pos]

    def copy(self, i, p):
        start = (3*i + p) * (self.la + 1)
        sign = self.bits[start]
        index = 0
        for j in range(1, self.la + 1):
            index = 2*index + self.bits[start + j]
        return self.n + 1 + 6*index + 3*sign + p

    def high(self, i, pos):
        h, z, l = self.star, self.star + 1 + i, self.base
        if pos < l:
            return self.line((self.copy(i, 0), self.copy(i, 1), z), pos)
        pos -= l
        if pos < 2*l + 3:
            neg = pos >= l + 1
            return self.line((-z, self.copy(i, 2), -h if neg else h),
                             pos - (l + 1)*neg)
        pair, pos = divmod(pos - (2*l + 3), 2*l + 5)
        neg = pos >= l + 2
        a, b = divmod(pair, 3)
        x = self.n + 1 + 6*i
        return self.line((-x - a, -x - 3 - b, -h if neg else h),
                         pos - (l + 2)*neg)

    def byte(self, pos):
        assert 0 <= pos < self.length
        if pos < self.header:
            if pos < 6:
                return b"p cnf "[pos]
            col, off = divmod(pos - 6, self.w + 1)
            return (32, 10)[col] if off == self.w else self.decimal(self.v, off)
        pos -= self.header
        if pos < self.block*self.m:
            return self.high(*divmod(pos, self.block))
        pos -= self.block*self.m
        if pos < self.group_bytes:
            i, off = self.locate(pos, self.quartets, self.groups)
            for omit in (4, 3, 2):
                row = tuple(4*i + j for j in range(1, 5) if j != omit)
                width = 5 + sum(1 + bisect_right(self.powers, x) for x in row)
                if off < width:
                    return self.line(row, off)
                off -= width
            raise AssertionError("quartet offset")
        i, off = divmod(pos - self.group_bytes, self.cycle_width)
        return self.line(tuple(self.low_end + 1 + (i + h) % self.r for h in range(3)), off)

    def bit(self, i):
        if i >= 8*self.length:
            return 2
        pos, shift = divmod(i, 8)
        return (self.byte(pos) >> (7 - shift)) & 1


def holds(cnf, assignment):
    return all(any(assignment[abs(l) - 1] == (l > 0) for l in row) for row in cnf)


def semantics():
    # The private z can be eliminated even with a fixed value of H.
    for a, b, c, h in product((False, True), repeat=4):
        choices = [z for z in (False, True)
                   if holds(gadget(1, 2, 3, 4, 5), (a, b, c, z, h))]
        assert bool(choices) == (a or b or c)
        assert not choices or c in choices
    for values in product((False, True), repeat=7):
        compatible = any(all(not bit or (slot // 3 == var)
                             for slot, bit in enumerate(values[:6])) for var in (0, 1))
        assert holds(consistency(1, 7), values) == compatible
    print("Truth tables: 16 fixed (A,B,C,H) settings with both z choices; 128 copy/H settings")

    # Exhaust every ordered input formula on one or two variables. Masks encode
    # satisfying assignments after eliminating z and the unconstrained star.
    for m in (1, 2):
        literals = tuple(x for i in range(1, m + 1) for x in (i, -i))
        rows = list(product(literals, repeat=3))
        states = [x for x in product((False, True), repeat=6)
                  if holds(consistency(1, 7), x + (False,))]
        assert len(states) == 15
        source_masks, lifted_masks = {}, {}
        for row in rows:
            source_masks[row] = sum(1 << j for j, assn in enumerate(product((False, True), repeat=m))
                                    if holds([row], assn))
            lifted_masks[row] = sum(1 << j for j, assn in enumerate(product(states, repeat=m))
                                    if any(assn[abs(x)-1][3*(x > 0)+p] for p, x in enumerate(row)))
        for source in product(rows, repeat=m):
            old, new = -1, -1
            for row in source:
                old &= source_masks[row]
                new &= lifted_masks[row]
            assert bool(old) == bool(new)
        print(f"λ={m.bit_length()-1} all {len(rows)**m:,} ordered formulas: satisfiability agrees")


def layout(la):
    m = 1 << la
    # Deliberate repetitions, contradictory units, opposite signs and extreme names.
    pool = [(1, 1, 1), (-1, -1, -1), (m, -m, 1), (m, -m, 1),
            (-m, -1, m), (1, 1, 1), (-1, 1, -m)]
    source = [pool[i % len(pool)] for i in range(m)]
    text, v, r = reference(source)
    bits = fixed_width(source)
    reader = Reader(bits)
    pair = Reader(bits + fixed_width([(-m, 1, 1)]*m), paired=True)
    assert reader.length == pair.length == len(text)
    assert reader.v == v and reader.r == r
    # Cross-check the constant-width cycle against the general digit-sum
    # formula including partial prefixes and both windows that wrap.
    assert all(reader.windows(i) == reader.cycle_width*i for i in range(r+1))
    wrap = reader.length - (reader.windows(r) - reader.windows(r - 2))
    assert text[wrap:].count(b"\n") == 2
    indices = range(len(text))
    for i in indices:
        assert reader.byte(i) == text[i], (la, i, text[i], reader.byte(i))
    # Exercise every MSB-first bit of the first formula on the paired source.
    # For λ≥1 this pair is UNSAT/SAT. At λ=0 every one-clause source formula
    # is satisfiable, so only the layout is tested for the unpromised pair.
    for i in indices:
        decoded = sum(pair.bit(8*i + j) << (7-j) for j in range(8))
        assert decoded == text[i], (la, i, decoded, text[i])
    assert pair.bit(8*len(text)) == pair.bit(8*len(text) + 99) == 2
    print(f"λ={la} m={m} N={reader.n} V=clauses={v} R={r} "
          f"bytes checked={len(indices)}/{len(text)} paired bits checked={8*len(indices)} "
          f"min occurrences=2 signed duplicates=0 repeated supports={10*m}")


if __name__ == "__main__":
    semantics()
    for level in (0, 1, 2, 4, 5):
        layout(level)
    print("PASS. Finite controls only. No RAM or asymptotic proof is certified here.")
