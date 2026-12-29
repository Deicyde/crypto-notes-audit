"""Run the two deterministic message rules separately, then check outputs and transcripts."""

from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O")
for n in range(1, 33):
    length = max(1, 2 * (n - 1))
    results = {}
    for x, y in product(range(n), repeat=2):
        transcript = []
        for turn in range(length):
            local = 2 * x if turn % 2 == 0 else 2 * y + 1
            transcript.append(any(transcript) or turn == local)
        result = min(2 * x, 2 * y + 1)
        assert transcript.count(False) == result
        assert results.setdefault(result, transcript) == transcript
    assert set(results) == set(range(2 * n - 1))
    if n >= 2:
        a, b = 2 * n - 3, 2 * n - 2
        assert results[a][:-1] == results[b][:-1] and results[a] != results[b]
print(
    "32 sizes, 11440 ordered bids. Every transcript depends only on the correct output."
)
print(
    "At every size 2 through 32, truncating one more message merges the top two outputs."
)
