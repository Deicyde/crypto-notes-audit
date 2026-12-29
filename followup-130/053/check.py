"""Check the integer rank inequalities under the strict width premise."""

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

for n in range(1,10001):
    bound = (n-1)//4
    assert 4*bound < n <= 4*(bound+1)
    low = 2*bound
    assert 2*low < n < 2*(n-low)
print("Strict rank separation checked for dimensions 1 through 10000")
