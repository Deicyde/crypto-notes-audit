"""Create Core.lean from pinned source plus the native Completion.lean proof.

Requires Python 3.10+, Git and a clone containing the specified commit.
Read the committed blobs, independently of the current checkout.
"""
from pathlib import Path
import hashlib
import subprocess
import sys

HERE = Path(__file__).resolve().parent
REV = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'
BASE = 'notes/000162-ram-time-in-less-space/lean/RamSpace/'
SOURCE = Path(sys.argv[1] if len(sys.argv) > 1 else HERE / '../../source').resolve()
assert len(sys.argv) <= 2, 'usage: python3 -B extract.py [path/to/crypto-notes]'

# Each range is inclusive. The scripts retain the full Formula.computes
# predicate. Only the default proof tactic is dropped from the declaration.
# The processor and the simulation proofs are verbatim.
ranges = [
    ('Definitions', '1 14 37-94 138'),
    ('AnyOperations/Statement', '10 34-43 113'),
    ('Background/Terms', '10-55 110'),
    ('Background/Numbering', '11-13 80-81 93-98 106-115 125 138 142 155 163-165 215'),
    ('Background/Calculus', '14-55 269-271'),
    ('Background/Strings', '11 69-71 88-93 163-165'),
    ('Programs/Scripts', '3-86'),
    ('Programs/Processor', '3-120'),
    ('Programs/Packing', '4-132 195 212'),
]

def excerpt(module, cuts):
    name = BASE + module + '.lean'
    blob = subprocess.check_output(['git', '-C', str(SOURCE), 'show', REV + ':' + name])
    lines = blob.decode('utf-8').splitlines(keepends=True)
    if module == 'Programs/Scripts':
        default = ' := by intros; space\n'
        assert lines[18].endswith(default)
        lines[18] = lines[18].removesuffix(default) + '\n'
    body = []
    for cut in cuts.split():
        left, _, right = cut.partition('-')
        start, end = int(left), int(right or left)
        assert 1 <= start <= end <= len(lines)
        body.append(''.join(lines[start-1:end]))
    stamp = hashlib.sha256(blob).hexdigest()
    return f'-- {module}.lean lines {cuts} (source SHA-256 {stamp})\n' + '\n'.join(body)

top = f"""-- Source revision {REV}
-- Conceptual models and their proofs are the pinned source slices below.
-- Programs/Scripts.lean:19 omits the default proof tactic for Formula.computes.
-- Every formula still has precisely the original proof obligation.
-- No space compiler, processor uniformity proof or field evaluation is rebuilt.
"""
parts = [top] + [excerpt(module, cuts) for module, cuts in ranges]
proof = (HERE / 'Completion.lean').read_text()
expected = 'import RamSpace.Programs.Packing\n'
assert proof.startswith(expected)
parts.extend(['#print axioms RamSpace.Processor.run_machine\n#print axioms RamSpace.Processor.haltsWith_machine\n',
              '-- Local proof from Completion.lean, with the import supplied above.\n' + proof.removeprefix(expected)])
output = '\n'.join(parts)
# Keep the source declarations and use only their required imports.
imports = """import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Linarith
"""
assert output.count('import Mathlib\n') == 1
output = output.replace('import Mathlib\n', imports)
assert 'sorry' not in output and 'native_decide' not in output
(HERE / 'Core.lean').write_text(output)
print(f'Core.lean, {len(output.splitlines())} lines, SHA-256 {hashlib.sha256(output.encode()).hexdigest()}')
