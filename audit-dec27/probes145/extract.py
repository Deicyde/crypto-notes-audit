"""Read exactly the pinned core decision-tree declarations."""
from pathlib import Path
import sys

root = Path(sys.argv[1]) / 'notes' / '000017-index-of-encryption-and-complexity-notes'
src = root / 'lean/shared/Shared/Complexity/Definitions/DecisionTree.lean'
body = 'import Std\n'+'\n'.join(src.read_text().splitlines()[6:35])
body += '\nend Complexity\n'+(Path(__file__).resolve().parent/'Paths.lean.in').read_text()
Path(sys.argv[2]).write_text(body)
