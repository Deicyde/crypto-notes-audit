"""Replay the exact high-order rank lemmas with a model of the public control tree."""
from pathlib import Path
import sys

source = Path(sys.argv[1]) / 'notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/UniqueSinks.lean'
position = '\n'.join(source.read_text().splitlines()[167:200])
here = Path(__file__).resolve().parent
Path(sys.argv[2]).write_text('import Std\nnamespace Three168\nlocal notation "ℕ" => Nat\n'
                            + '''@[simp] theorem Bool.lt_iff {a b : Bool} : a < b ↔ a = false ∧ b = true := by
  cases a <;> cases b <;> decide
''' + position + '\n\n' + (here/'History.lean.in').read_text())
