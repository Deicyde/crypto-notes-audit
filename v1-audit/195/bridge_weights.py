"""Independent binary moment checks for different row and column caps."""
if not __debug__:
    raise RuntimeError("Run with Python assertions enabled.")


def support(n):
    """Exponents after expanding (1+X)^n in characteristic two."""
    result = [0]
    bit = 1
    while bit <= n:
        if n & bit:
            result += [k+bit for k in result]
        bit *= 2
    return result


def check(h):
    period = h*h-1
    # Each key (i,j) stands for D^i W^j, contributing column weight i+2j.
    terms = [(r*h//2, (4-r)*h//4) for r in range(1, 4)]
    terms += [(r*h//2, 0) for r in range(4, 2*h)]
    column = {(i+2*j) % period for i, j in terms}
    expanded = set()
    for i, j in terms:
        # D=B+1 and W=Z+1. Add coefficients in F_2 before looking at weights.
        expanded ^= {(a, b) for a in support(i) for b in support(j)}
    assert (0, 0) in expanded
    expanded.remove((0, 0))
    row = {(h*(2*a+b)) % period for a, b in expanded}
    assert min(row) == 2*h-1 and min(column) == 2*h
    assert all((j-u) % period for j in range(2*h-1) for u in row)
    assert all((j-u) % period for j in range(2*h) for u in column)
    print(f"h={h}: row residues {min(row)}..{max(row)}, "
          f"column residues {min(column)}..{max(column)}; "
          f"excluded caps ({2*h-2}, {2*h-1}) for nonzero fiber sum")


if __name__ == "__main__":
    for h in (8, 16, 32, 64, 128, 256):
        check(h)
