"""Exact finite evaluation of the fixed geometric cube. No decision-tree search."""
from itertools import product


def point(v):
    x = [0] * len(v)
    tail = 0
    for i in reversed(range(len(v))):
        x[i] = v[i] * (1 + 2 * tail)
        tail += x[i]
    return tuple(x)


def predicted(s, v):
    mismatch = next((i for i in range(len(s)) if s[i] != v[i]), len(s))
    return tuple(int((i == mismatch) or (i > mismatch and v[i])) for i in range(len(s)))


def run(d):
    V = list(product(range(2), repeat=d))
    X = {v: point(v) for v in V}
    B = 3**d + 1
    scale = B**d
    tiny = {v: sum(a * B**(d-1-i) for i, a in enumerate(x)) for v, x in X.items()}
    assert all(0 <= y < scale for y in tiny.values())
    assert len(set(tiny.values())) == len(V)
    for s in V:
        c = [2 * s[i] - 1 - 2 * sum(s[:i]) for i in range(d)]
        values = {v: sum(a*b for a, b in zip(c, x)) for v, x in X.items()}
        score = {v: values[v] * scale + tiny[v] for v in V}
        assert len(set(score.values())) == len(V)
        assert max(V, key=score.get) == s
        for v in V:
            out = []
            deficit = 0
            for i in range(d):
                w = v[:i] + (1-v[i],) + v[i+1:]
                direction = 2 * s[i] - 1 - 2 * deficit
                assert values[w] - values[v] == (X[w][i] - X[v][i]) * direction
                out.append(int(score[w] > score[v]))
                deficit = (1 + 2 * v[i]) * deficit + int(v[i] != s[i])
            assert tuple(out) == predicted(s, v)
    print(f"d={d} objectives={2**d} response vectors={4**d} directed comparisons={d*4**d}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled")
    for dimension in range(1, 8):
        run(dimension)
