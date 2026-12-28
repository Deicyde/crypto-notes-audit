"""Independent full-support traces and cover decisions in small dimensions."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from runpy import run_path


def modular_traces(n):
    # Over F17 scale the first coefficient to one. Initially the subset sums
    # of that coordinate are 0 and 1. Bit x of masks[r] means sum(x) = r.
    def extend(i, masks):
        for minus_a in range(1, 17):
            if i == n-1:
                # Only the zero residue is needed in the last step.
                yield masks[0] | (masks[minus_a] << (1 << i))
            else:
                yield from extend(i+1, [
                    masks[r] | (masks[(r+minus_a) % 17] << (1 << i))
                    for r in range(17)
                ])

    return set(extend(1, [1, 2]+[0]*15))


def reflect(row, v):
    result = 0
    while row:
        bit = row & -row
        result |= 1 << ((bit.bit_length()-1) ^ v)
        row -= bit
    return result


def exclude(n, rows):
    # A largest row can be reflected to contain zero. For later steps use
    # all translates, with no identification under coordinate permutations.
    m = n//2+1
    N = 1 << n
    limit = max(map(int.bit_count, rows))
    first = {r for r in rows if r.bit_count()*m >= N}
    candidates = {}
    for depth in range(1, m-1):
        candidates[depth] = {reflect(r, v) for r in rows
                             if r.bit_count()*(m-depth) >= N-depth*limit
                             for v in range(N)}

    def choose(need, depth):
        if depth == m-1:
            assert need
            # Every last row must contain the first remaining vertex.
            yield reflect(need, (need & -need).bit_length()-1)
            return
        for r in candidates[depth]:
            if (need & r).bit_count()*(m-depth) >= need.bit_count():
                yield from choose(need & ~r, depth+1)

    final = {mask for row in first for mask in choose(((1 << N)-1) ^ row, 1)}
    for mask in final:
        assert not any(mask & r == mask for r in rows)
    print(f'n={n} first choices={len(first)} final residual sets={len(final)} covers=0')


if __name__ == '__main__':
    independent = {n: modular_traces(n) for n in (4, 5, 6)}
    for n in (4, 6):
        exclude(n, independent[n])
    # Only this last comparison calls the original implementation.
    with redirect_stdout(StringIO()):
        original = run_path(str(Path(__file__).resolve().parent / 'redundancy.py'))
    for n, masks in independent.items():
        assert masks == original['traces'](n)[1]
        print(f'n={n} normalized normals={16**(n-1)} equal trace sets={len(masks)}')
