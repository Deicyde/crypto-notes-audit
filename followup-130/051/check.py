"""Compare printed and formal counts with the eventual error bound."""

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

for j in range(9):
    for n in range(1,1025):
        printed = 2*n**(j+1)
        formal = 2*(n**j+1)*(n+2)
        assert formal-printed == 4*n**j+2*n+4
        if n >= 256:
            assert formal**2 <= 2**n
print("9216 count differences checked")
print("Both rates meet the target for j from 0 to 8 and n from 256 to 1024")
