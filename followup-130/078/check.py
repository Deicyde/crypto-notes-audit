from math import comb

if not __debug__:
    raise SystemExit("Use Python without -O")

for votes in range(1, 257):
    tail = sum(comb(votes, good) * 2**good for good in range(votes // 2 + 1))
    assert tail * 18**votes <= 3**votes * 17**votes
    if votes == 2:
        assert tail == 5
    if votes >= 4:
        assert votes**2 <= 2**votes
print("Checked 256 ideal binomial tails, charging ties to the error")
