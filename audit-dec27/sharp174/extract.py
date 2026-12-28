"""Extract full source definitions and the original tree constructor."""
from pathlib import Path
from sys import argv

root = Path(argv[1]) / 'notes'
shared = root/'000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems'
note = root/'000174-random-3cnf-hard-for-res-parity/lean/DenseCNF'
body = 'import Std\n'
for name in ['CNF.lean', 'Derivation.lean', 'Resolution.lean']:
    text = (shared/name).read_text()
    body += text[text.index('namespace ProofSystems'):] + '\n'
body += 'namespace DenseCNF\nopen ProofSystems\nvariable {V : Type}\n'
body += '\n'.join((note/'Definitions.lean').read_text().splitlines()[34:40])
body += '\nend DenseCNF\n'
Path(argv[2]).write_text(body)
