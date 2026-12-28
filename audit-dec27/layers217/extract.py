"""Compile the pinned circuit, value and two-layer definitions with Std."""
from pathlib import Path
import sys

root = Path(sys.argv[1])/'notes'
common = root/'000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity'
source = root/'000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing'


def snippet(file, start, end):
    return '\n'.join(file.read_text().splitlines()[start-1:end])+'\n'


body = 'import Std\nlocal notation "ℕ" => Nat\n'
body += snippet(common/'Definitions/Circuit.lean',9,64) + 'end Complexity\n'
body += snippet(common/'Boolean/Basic.lean',13,21) + snippet(common/'Boolean/Basic.lean',35,50)
body += '''end Circuit
end Complexity
namespace HypercubeSlicing
open Complexity
abbrev Vertex (ι : Type) := ι → Bool
'''
body += snippet(source/'Parity/GatesAndWires.lean',15,24)
body += (Path(__file__).resolve().parent/'Prune.lean.in').read_text()
Path(sys.argv[2]).write_text(body)
