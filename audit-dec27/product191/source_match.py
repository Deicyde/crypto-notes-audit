"""Optional comparison against a local copy of the pinned upstream source."""
import hashlib
from pathlib import Path
import sys

root = Path(sys.argv[1]) / 'notes/000191-matrix-mortality-undecidable/lean/MatrixMortality'
local = Path(__file__).with_name('Geometry.lean').read_text(encoding='utf-8')
for name, digest, ranges in [
    ('Machines.lean', 'f47efe050af1342696f3a28f146cdfc320daa1f1da9f31a0d145fe3d4b97bb32',
     [(18, 18), (33, 38)]),
    ('TwoByTwo/Graph.lean', 'dc3ca0e231f8d97e738e5b145f7d1ab1097bff085d7e52e757ea75431d535201',
     [(55, 67)])]:
    data = (root / name).read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise SystemExit(f'{name} differs from pin')
    lines = data.decode('utf-8').splitlines()
    for start, end in ranges:
        part = '\n'.join(lines[start-1:end]).replace('ℕ', 'Nat')
        if not part or part not in local:
            raise SystemExit(f'{name} lines {start}-{end} mismatch')
        print(f'{name} lines {start}-{end} match')
