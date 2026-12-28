"""Use the sibling upper proof and exactly the same upstream declarations."""
from pathlib import Path
import subprocess, sys

base = Path(__file__).resolve().parent
upper = base.parent/'upper'
src = Path(sys.argv[1]).resolve()
tree = subprocess.check_output([sys.executable, '-I', '-B', 'extract.py', str(src), 'Upper'], cwd=upper).decode()
proof = (base/'Grid.lean').read_text()
extra, body = proof.split('import Upper\n',1)
print(extra + tree + '\n' + body)
