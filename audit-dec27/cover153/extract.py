"""Assemble the pinned definitions without modifying their bodies."""
from pathlib import Path
from sys import argv

root = Path(argv[1]) / 'notes'
shared = root/'000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems'
note = root/'000153-matching-monotone-exponential/lean/MonotoneMatching'
body = 'import Std\n'
for name in ['CNF.lean', 'Derivation.lean', 'Resolution.lean']:
    text = (shared/name).read_text()
    # Omit only imports and introductory module prose.
    body += text[text.index('namespace ProofSystems'):] + '\n'
body += 'namespace MonotoneMatching\nopen ProofSystems\nlocal notation "ℕ" => Nat\n'
for file, start, end in [('Definitions.lean',155,161),('Statements.lean',93,95)]:
    body += '\n'.join((note/file).read_text().splitlines()[start-1:end]) + '\n'
body += 'end MonotoneMatching\n'
Path(argv[2]).write_text(body)
