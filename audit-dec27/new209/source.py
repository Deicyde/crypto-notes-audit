"""Verify every copied Lean fragment against the pinned text before compiling."""
from hashlib import sha256
from pathlib import Path
import re
import sys

folder = Path(sys.argv[1]) / "notes/000209-or-probabilistic-degree-real/lean/OrDegree"
pins = {
    "Facts": ("43fdd2e0ed521cb0a76dffe80c6aeabc85ecadb5e989f98ef168e881ddf92d5b",
              [(12, 26), (30, 30)]),
    "Rounds/Score": ("8b1334c3d2e20ae0306df75be48e097c4ee5f316d6972177552c2829a763f4d6",
                     [(16, 57), (73, 83)]),
    "Rounds/Unions": ("9d173c2c6126072dcd144dd5b7e2d605a091e41e8585930c4c5a19f482059905",
                      [(17, 34)]),
    "Rounds/GoodRound": ("2523477c5df43110515d7d7a630f768e8ebc2544edd21d3b5fd34a6c1b74f597",
                         [(16, 23)]),
}
fragments = {}
for name, (digest, ranges) in pins.items():
    data = (folder / (name + ".lean")).read_bytes()
    assert sha256(data).hexdigest() == digest
    for start, end in ranges:
        label = f"{name} {start}-{end}"
        fragments[label] = "\n".join(data.decode().splitlines()[start-1:end])

text = Path("Witness.lean").read_text()
actual = re.findall(r"^-- source (.+?)\n(.*?)\n-- end source$", text, re.M | re.S)
assert actual == list(fragments.items()), "upstream excerpts differ"
