"""Check padding lengths at each possible alignment of all six listed modes."""
cases = 0
for capacity,suffix in [(448,2),(512,2),(768,2),(1024,2),(256,4),(512,4)]:
    r = 1600-capacity
    for m in range(r):
        zeros = (r - (m+suffix+2) % r) % r
        shortest = ((m+suffix+2+r-1)//r)*r
        assert 0 <= zeros < r
        assert m+suffix+2+zeros == shortest
        assert suffix+2+zeros <= 2*r
        assert (shortest > r) == (m+suffix+2 > r)
        cases += 1
print(f"Compared {cases} suffix and block alignments.")
