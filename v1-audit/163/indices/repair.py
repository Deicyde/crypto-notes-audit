"""Independent finite checks for the alternative numbering in Repair.md."""
from itertools import product


def starts(m, base=10):
    power = 1
    while power <= 6*m:
        power *= base
    return power, power if power <= 13*m else power // base


# Input literals are signed, one-based integers. The output uses printed names.
def clauses(source, q):
    m = len(source)
    rows = [tuple(q + 6*(abs(x)-1) + 3*(x > 0) + p for p, x in enumerate(c))
            for c in source]
    for sign in (1, -1):
        for i, p, r in product(range(m), range(3), range(3)):
            rows.append((-(q+6*i+p), -(q+6*i+3+r), sign*(q+6*m)))
    return rows


def dimacs(rows):
    maximum = max(abs(x) for row in rows for x in row)
    header = f"p cnf {maximum} {len(rows)}\n"
    return (header + "".join(f"{a} {b} {c} 0\n" for a, b, c in rows)).encode("ascii")


def masks(first, n):
    # Bit a records truth under assignment a to the n consecutive names.
    full = (1 << (1 << n)) - 1
    lut = {}
    for j in range(n):
        t = sum(1 << a for a in range(1 << n) if (a >> j) & 1)
        lut[first+j], lut[-(first+j)] = t, full ^ t
    return full, lut


def sat(rows, table):
    result, lut = table
    for a, b, c in rows:
        result &= lut[a] | lut[b] | lut[c]
    return bool(result)


def exhaustive():
    power, q = starts(2)
    original, shifted = masks(1, 2), masks(q, 13)
    counts = [0, 0]
    for xs in product((-2, -1, 1, 2), repeat=6):
        source = (xs[:3], xs[3:])
        answer = sat(source, original)
        new = clauses(source, q)
        old = clauses(source, power)
        assert new == [tuple(x + (power-q if x < 0 else q-power) for x in row) for row in old]
        assert sat(new, shifted) == answer
        counts[answer] += 1
    print(f"m=2 exhaustive: {sum(counts)} sources, {counts[1]} SAT, {counts[0]} UNSAT, "
          "8192 assignments to 13 used names per output")


def local_reader(la, q, read):
    """Compute the pair length and a random-access byte reader from source bits."""
    m = 1 << la
    head = f"p cnf {q+6*m} {19*m}\n".encode("ascii")
    w = 3*len(str(q)) + 5
    length = len(head) + m*w + 9*m*(w+2) + 9*m*(w+3)

    def byte_at(k):
        side, k = divmod(k, length)
        if k < len(head):
            return head[k]
        k -= len(head)
        if k < m*w:
            i, off = divmod(k, w)
            names = []
            for p in range(3):
                start = (3*(side*m+i)+p)*(la+1)
                g = read(start)
                index = 0
                for pos in range(1, la+1):
                    index = 2*index + read(start+pos)
                names.append(str(q + 6*index + 3*g + p))
            return ord((" ".join(names) + " 0\n")[off])
        k -= m*w
        negative = k >= 9*m*(w+2)
        if negative:
            k -= 9*m*(w+2)
        t, off = divmod(k, w + 2 + negative)
        i, z = divmod(t, 9)
        p, r = divmod(z, 3)
        last = -(q+6*m) if negative else q+6*m
        return ord(f"-{q+6*i+p} -{q+6*i+3+r} {last} 0\n"[off])

    return 2*length, byte_at


def layouts():
    total = 0
    for la in range(1, 10):
        m = 1 << la
        tail = [(i, -i, m+1-i) for i in range(1, m-1)]
        yes = [(1,)*3, (m,)*3] + tail
        no = [(1,)*3, (-1,)*3] + tail
        power, q = starts(m)
        for first, second in ((yes, no), (no, yes)):
            bits = "".join(str(int(x > 0)) + format(abs(x)-1, f"0{la}b")
                           for row in first + second for x in row)
            for offset in sorted({power, q}):
                pair = [clauses(s, offset) for s in (first, second)]
                for rows in pair:
                    assert len(rows) == 19*m
                    assert all(len(set(map(abs, row))) == 3 for row in rows)
                    names = {abs(x) for row in rows for x in row}
                    assert names == set(range(offset, offset+6*m+1))
                    assert len({len(str(x)) for x in names}) == 1
                    assert (max(names) <= len(rows)) == (offset == q)
                direct = b"".join(map(dimacs, pair))
                n, reader = local_reader(la, offset, lambda i: int(bits[i]))
                assert len(direct) == n and direct == bytes(map(reader, range(n)))
                total += n
        print(f"m={m}: printed maximum {power+6*m}, revised {q+6*m}, clauses {19*m}")
    print(f"both pair orders, original and revised layouts: {total} bytes checked")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so checks are enabled.")
    exhaustive()
    layouts()
