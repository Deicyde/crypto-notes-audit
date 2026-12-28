"""Independent finite checks for the actual layers and end-marker conventions of Note 166."""
from collections import deque
from itertools import product


def image(x, a, h):
    if a == "P":
        return (x & ~3) | ((x & 1) << 1) | ((x & 2) >> 1)
    if a == "R":
        return ((x * 2) % (1 << h)) | (x >> (h-1))
    if a == "U":
        return x | ((x & 1) << 1)
    assert a == "D"
    return x & ~1


def run(x, w, h):
    for a in w:
        x = image(x, a, h)
    return x


def spell(h):
    # Shortest paths from all ordered pairs to (0,1), by reverse search.
    path = {(0, 1): ""}
    q = deque(path)
    while q:
        pair = q.popleft()
        for a in "PR":
            prev = tuple(((1-i if i < 2 else i) if a == "P" else (i-1) % h) for i in pair)
            if prev not in path:
                path[prev] = a + path[pair]
                q.append(prev)
    assert len(path) == h * (h-1)

    def conjugate(x, y, a):
        w = path[x, y]
        rev = "".join("P" if c == "P" else "R" * (h-1) for c in w[::-1])
        result = 2 * (w + a + rev)
        assert len(result) <= 2 * h**3
        return result

    def delete(i):
        return conjugate(i, (i+1) % h, "D")

    def move(i, j):
        return conjugate(i, j, "U") + delete(i)

    b = h-1

    def cycle(n):
        return (move(n-1, b) + "".join(move(i-1, i) for i in range(n-1, 0, -1))
                + move(b, 0))

    return {a: delete(b) + w for a, w in
            zip("PRUD", (cycle(2), cycle(b), conjugate(0, 1, "U"), delete(0)))}


def layer_checks():
    tested = 0
    for h in list(range(3, 17)) + [20, 23, 30, 37]:
        for a, word in spell(h).items():
            assert len(word) % 2 == 0 and len(word) <= (2*h+1)*2*h**3
            for i in range(h):
                y = 0 if i == h-1 else image(1 << i, a, h-1)
                assert run(1 << i, word, h) == y
                tested += 1
            for period in range(1, 129):
                extra = (-len(word)) % (2*period)
                assert extra % 2 == 0 and extra < 2*period
                assert (len(word)+extra) % period == 0
                assert run((1 << h)-2, "P"*extra, h) == (1 << h)-2
    print(f"4 letters, 18 widths, {tested} rows, lengths aligned to periods 1..128")


# A two-state transducer stops with -1 (reject or loop), -2 (accept), or exits
# in 0 or 1. Represent motions by (next state, displacement).
def transitions(ds):
    return product([-1, -2] + list(product(range(2), ds)), repeat=2)


def summary(cells):
    def evaluate(q):
        head, seen = 0, set()
        while head >= 0:
            if (q, head) in seen:
                return -1
            seen.add((q, head))
            z = cells[head][q]
            if isinstance(z, int):
                return z
            q, d = z
            head += d
        return q
    return tuple(map(evaluate, range(2)))


def prepend(letter, right):
    # Replace the entire suffix by a single cell with only terminal or left moves.
    compressed = tuple(x if x < 0 else (x, -1) for x in right)
    return summary([letter, compressed])


def tail_checks():
    count, periods = 0, set()
    for u, end in product(transitions((-1, 0, 1)), transitions((-1, 0))):
        first, t = {}, summary([end])
        for n in range(17):
            assert t == summary([u]*n + [end])
            if t in first:
                p = n - first[t]
                periods.add(p)
                assert all(summary([u]*k+[end]) == summary([u]*(k+p)+[end])
                           for k in range(n, n+2*p+1))
                break
            first[t] = n
            t = prepend(u, t)
        else:
            raise AssertionError
        count += 1
    assert count == 2304 and 2 in periods
    print(f"{count} two-state unary transitions with right end marker, periods {sorted(periods)}")


def join_checks():
    # Both ordinary cells and both end markers vary independently.
    def direct(cells, q, i):
        seen = 0
        while i < len(cells):
            assert i >= 0
            flag = 1 << (2*i+q)
            if flag & seen:
                return -1
            seen |= flag
            edge = cells[i][q]
            if isinstance(edge, int):
                return edge
            q, d = edge
            i += d
        return q

    def left(block):
        return tuple(tuple(direct(block, q, i) for q in range(2)) for i in (0, 1))

    def join(q, start, back, tail):
        q = start[q]
        seen = 0
        while q >= 0:
            if seen & (1 << q):
                return -1
            seen |= 1 << q
            q = tail[q]
            if q >= 0:
                q = back[q]
        return q

    letters = list(transitions((-1, 0, 1)))
    rights = [(block, summary(block)) for block in product(letters, transitions((-1, 0)))]
    count = 0
    for block in product(transitions((0, 1)), letters):
        start, back = left(block)
        for suffix, tail in rights:
            cells = block + suffix
            for q in range(2):
                assert direct(cells, q, 0) == join(q, start, back, tail)
                count += 1
    print(f"{count} two-state four-cell runs checked by direct simulation and summary composition")


if __name__ == "__main__":
    assert __debug__
    layer_checks()
    tail_checks()
    join_checks()
