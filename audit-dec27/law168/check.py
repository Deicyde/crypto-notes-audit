"""Independent finite rank and threshold checks. Optional source root argument."""
from hashlib import sha256
from itertools import product
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Enable Python assertions")

def recursion(text):
    return text[text.index("def position : "):].split("\n\n",1)[0]

copy = recursion(Path("Queries.lean").read_text(encoding="utf8"))
assert sha256(copy.encode()).hexdigest() == "2bb18443be2cb08d3bb6bb8a919910bf4fe6ace3dffbfedd439e6e7c3c81edfa"
if len(sys.argv) == 2:
    path = Path(sys.argv[1]) / "notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/UniqueSinks.lean"
    assert sha256(path.read_bytes()).hexdigest() == "1da84df8a78ae434681b65efc6b4603f7ae8194371ad8f7f55817c7f151ea6aa"
    assert recursion(path.read_text(encoding="utf8")) == copy
else:
    assert len(sys.argv) == 1

def rank(s,n):
    return sum(2**(n-i-1) if bit else 1 for i, bit in enumerate(s))

def decode(j,n):
    bits = []
    for i in reversed(range(n)):
        if j == 0:
            break
        bit = int(j >= 2**i)
        bits.append(bit)
        j -= 2**i if bit else 1
    return tuple(bits)

total = 0
for n in range(1,14):
    histories = sorted(s for k in range(n) for s in product([0,1], repeat=k))
    assert len(histories) == 2**n-1
    for j,s in enumerate(histories):
        assert rank(s,n) == j
        assert decode(j,n) == s
    # The remaining high string is off the short-list promise.
    assert len(decode(2**n-1,n)) == n
    total += len(histories)
print(f"Ranks, widths 1 through 13 | {total} legal short lists, one unused high string per width")

P,h,L = 35,1,1
n = 4*P*h*16**L
assert 36*(P-1) < P*P and n == 32*2*P
print(f"Restricted promise | {2*P} inputs in dimension {n}, zero-query success at least 32/n")

cases = 0
for P,h,L in product([1,2,16,35],[1,2,99],range(1,8)):
    for Q in [0,1,P**L,2**128]:
        n = 4*P*h*16**L
        assert n*(4*Q+1)**2*(L+1) < n**2*(2*Q+1)**2
        cases += 1
print(f"Two-call margin | {cases} exact integer checks at minimum allowed dimensions")
