"""Exact small-graph checks for Graph214.md, standard Python 3.10+."""
from itertools import combinations, permutations
from math import factorial


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length()-1
        mask ^= low


def representatives(n):
    """Partition all labelled graphs by vertex-permutation orbits."""
    pairs = list(combinations(range(n), 2))
    indices = {e: i for i, e in enumerate(pairs)}
    action = [[1 << indices[tuple(sorted((p[u], p[v])))] for u, v in pairs]
              for p in permutations(range(n))]
    seen = set()
    for mask in range(1 << len(pairs)):
        if mask not in seen:
            chosen = tuple(bits(mask))
            orbit = {sum(perm[i] for i in chosen) for perm in action}
            assert not seen.intersection(orbit)
            seen.update(orbit)
            yield [pairs[i] for i in chosen], len(orbit)
    assert len(seen) == 1 << len(pairs)


def components(rows):
    remaining = (1 << len(rows))-1
    while remaining:
        part = remaining & -remaining
        while True:
            grown = part
            for i in bits(part):
                grown |= rows[i]
            if part == grown:
                break
            part = grown
        remaining ^= part
        yield part


def perfect(vertices, edges):
    if not vertices:
        return True
    v = min(vertices)
    return any(perfect(vertices - set(e), edges)
               for e in edges if v in e and set(e) <= vertices)


def unions(rows):
    out = [0]
    for row in rows:
        out += [a | row for a in out]
    return out


def stripped_test(rows, slots, target):
    """Use one slot per unary row, then demand 2k-1 for the other rows."""
    rows = [a & ~(1 << target) if slots == 0 else a for a in rows]
    capacity = [2]*len(rows)
    capacity[target] = slots
    rest = []
    for row in rows:
        if not row:
            return False
        if row.bit_count() == 1:
            capacity[row.bit_length()-1] -= 1
        else:
            rest.append(row)
    if min(capacity) < 0:
        return False
    first = sum(1 << i for i, c in enumerate(capacity) if c > 0)
    second = sum(1 << i for i, c in enumerate(capacity) if c > 1)
    return all((support & first).bit_count() + (support & second).bit_count()
               >= 2*mask.bit_count()-1 for mask, support in enumerate(unions(rest)))


def product_coefficients(matrix):
    """Multiply the signed forms in Z[x]/(x_i^3), with two bits per exponent."""
    terms = {0: 1}
    for row in matrix:
        out = {}
        for i, a in enumerate(row):
            if not a:
                continue
            unit = 1 << (2*i)
            for exps, coeff in terms.items():
                if exps & (unit << 1):
                    continue
                d = exps+unit
                out[d] = out.get(d, 0) + a*coeff
        terms = {d: a for d, a in out.items() if a}
    return terms


def repeated_columns(matrix, terms):
    """Direct permutation expansion, including zero coefficients."""
    n = len(matrix)
    for d in range(3**n):
        exponents = [(d//(3**i)) % 3 for i in range(n)]
        if sum(exponents) != n:
            continue
        cols = [i for i, t in enumerate(exponents) for _ in range(t)]
        permanent = 0
        for perm in permutations(cols):   # identical labels still occur factorially
            a = 1
            for row, col in zip(matrix, perm):
                a *= row[col]
            permanent += a
        coeff = terms.get(sum(t << (2*i) for i, t in enumerate(exponents)), 0)
        for t in exponents:
            coeff *= factorial(t)
        assert permanent == coeff


def omitted_variables(matrix):
    """Certificates from zeroing selected variables, never from evaluation at random points."""
    m = len(matrix)
    missed = set(range(m))
    width = (m+1)//2 + 1
    for start in range(m):
        subset = [(start+i) % m for i in range(width)]
        if not missed-set(subset):
            continue
        terms = product_coefficients([[row[i] for i in subset] for row in matrix])
        if terms:
            missed.intersection_update(subset)
            for j, i in enumerate(subset):
                if i in missed and any(not ((d >> (2*j)) & 3) for d in terms):
                    missed.remove(i)
    return set(range(m))-missed


def main():
    graphs = labelled = row_sets = connected = choices = products = 0
    no_two = fixed_ok = fixed_unknown = fixed_unknown_checked = 0
    for n in range(7):
        count = 0
        for edges, orbit in representatives(n):
            count += 1
            graphs += 1
            labelled += orbit
            m = len(edges)
            matrix = [[int(u in e)-int(v in e) for e in edges] for u, v in edges]
            rows = [sum(1 << i for i, a in enumerate(row) if a) for row in matrix]
            assert all(row == sum(1 << j for j, h in enumerate(edges)
                                   if j != i and set(e).intersection(h))
                       for i, (e, row) in enumerate(zip(edges, rows)))
            comp = list(components(rows))
            defect = 0
            for part in comp:
                sub = [edges[i] for i in bits(part)]
                vertices = {v for e in sub for v in e}
                if len(sub) == len(vertices)-1 and perfect(vertices, sub):
                    defect += 1
            neighborhoods = unions(rows)
            row_sets += len(neighborhoods)
            assert max(k.bit_count()-t.bit_count()
                       for k, t in enumerate(neighborhoods)) == defect
            if not m or 0 in rows:
                continue

            singles = sum(1 << i for i, t in enumerate(rows) if t.bit_count() == 1)
            pairs = sum(1 << i for i, t in enumerate(rows) if t.bit_count() == 2)
            for j, neighborhood in enumerate(neighborhoods):
                need = 2*j.bit_count()-(j & singles).bit_count()
                assert 2*neighborhood.bit_count() >= need

            if len(comp) != 1 or len({v for e in edges for v in e}) != n:
                continue
            connected += 1
            terms = None
            if m <= 10:
                terms = product_coefficients(matrix)
                assert terms
                products += 1
                if m <= 5:
                    repeated_columns(matrix, terms)
            else:
                omitted = omitted_variables(matrix)

            for f, adjacent in enumerate(rows):
                choices += 1
                s = (singles & adjacent).bit_count()
                middle = n == 4 and m == 3 and all(
                    sum(v in e for e in edges) == 2 for v in edges[f])
                assert (s == 2) == middle and s <= 2
                assert stripped_test(rows, 1, f) == (not middle)
                no_two += int(middle)
                can_fix = s == 0 and bool(singles or (adjacent & pairs))
                assert stripped_test(rows, 0, f) == can_fix
                fixed_ok += int(can_fix)
                fixed_unknown += int(not s and not can_fix)
                if terms is not None:
                    minimum = min((d >> (2*f)) & 3 for d in terms)
                    assert minimum >= s
                    assert (minimum <= 1) == (not middle)
                    zero = minimum == 0
                else:
                    zero = f in omitted
                assert zero == (s == 0)
                fixed_unknown_checked += int(zero and not can_fix)
        assert count == [1, 1, 2, 4, 11, 34, 156][n]
    print(f'0..6 vertices: {graphs} graph representatives, {labelled} labelled graphs, {row_sets} representative row sets')
    print('Raw deficiency formula and graph demand bounds passed.')
    print(f'Connected eligible graphs: {connected}, distinguished edge choices: {choices}')
    print(f'Two-value test failures: {no_two} (middle of the three-edge path)')
    print(f'Fixed-value test successes: {fixed_ok}, inconclusive without a forced conflict: {fixed_unknown}')
    print(f'Exact polynomial products for {products} connected graphs with at most ten edges.')
    assert fixed_unknown == fixed_unknown_checked
    print(f'Additional fixed-edge certificates from direct multiplication: {fixed_unknown_checked}')
    # Center first, f the first leaf. Its value is fixed, so remove its column.
    star = [[int(i != j) for j in (1, 2, 3)] for i in range(4)]
    assert product_coefficients(star)[2+4+16] == 4
    # Path v0-v1-v2-v3. Offsets 1,0,0,2 rule out middle weights 1 and 2.
    for t in (1, 2):
        for x in (-3, 0, 7):
            for z in (-2, 1, 8):
                assert 1+x == x+t or t+z == z+2
    print('Four-leaf star coefficient = 4. Three-edge path obstruction checked.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Use Python without -O to run the assertions.')
    main()
