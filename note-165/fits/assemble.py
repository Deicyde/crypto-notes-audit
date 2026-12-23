"""Regenerate the two strengthened statements and their proofs from pinned Git sources."""
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
repo = Path(sys.argv[1]).resolve()
pin = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
root = "notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/"

def source(module):
    obj = f"{pin}:{root}{module}.lean"
    return subprocess.check_output(["git", "-C", str(repo), "show", obj], text=True)

def edit(s, changes):
    for old, new in changes:
        if s.count(old) != 1:
            raise ValueError(f"Expected exactly one occurrence of {old!r}")
        s = s.replace(old, new)
    return s

def block(s, start, end):
    lo = s.index(start)
    return s[lo:s.index(end, lo)].strip()

def write(name, pieces):
    (here / (name + ".lean")).write_text("\n\n".join(s.strip() for s in pieces) + "\n")

statements = source("Statements")
lib = source("Speedup")
mem = source("InMemory/Speedup")
notice = f"""-- Adapted from note 165 at {pin}.
-- See assemble.py for every change to the statement and final proof."""
positive = ("(C K : ℕ), ", "(C K : ℕ), 0 < C ∧ 0 < K ∧ ")
constants = ("M', V.C + 1, K * 5, ", "M', V.C + 1, K * 5 + 1, Nat.succ_pos _, Nat.succ_pos _, ")
room = """  have enough : x.length + m + 3 < 2 ^ w := by
    have slack : 0 < (t + 1) * (t + 1) := Nat.mul_pos t.succ_pos t.succ_pos
    omega
  have timeFits : t < 2 ^ w := by omega"""

lib_statement = edit(block(statements, "def Speedup :", "/--"), [
    ("def Speedup :", "def SpeedupWithRoom :"),
    positive,
    ("    (∀ y ∈ strings", "    LibraryRoom x t m w ∧\n    (∀ y ∈ strings"),
])
lib_proof = edit(block(lib, "theorem speedup :", "end RamLinearTime"), [
    ("theorem speedup : Speedup", "theorem speedup_with_room : SpeedupWithRoom"),
    constants,
    ("(t' := K * 5 * m)", "(t' := (K * 5 + 1) * m)"),
    ("    exact (Nat.mul_le_mul_left K", """    refine Nat.le_trans ?_ (Nat.mul_le_mul_right m (Nat.le_succ (K * 5)))
    exact (Nat.mul_le_mul_left K"""),
    ("  refine ⟨fun y hy u hu =>", room + """
  have fits : LibraryRoom x t m w := ⟨enough, timeFits, library_reads enough timeFits⟩
  refine ⟨fits, fun y hy u hu =>"""),
])
write("FitsLibrary", [
    "import RamLinearTime.Speedup", notice, "namespace RamLinearTime", "open Complexity.WordRAM",
    (here / "LibraryReads.lean.in").read_text(),
    """def LibraryRoom (x : Input) (t m w : ℕ) : Prop :=
  x.length + m + 3 < 2 ^ w ∧ t < 2 ^ w ∧
  ∀ y ∈ strings (2 ^ w) m, ∀ u < 2 ^ w, LibraryReads w ([x.length, t] ++ x.entries ++ y ++ [u])""",
    lib_statement, lib_proof,
    """theorem SpeedupWithRoom.forget (h : SpeedupWithRoom) : Speedup := by
  intro M d
  obtain ⟨V, C, K, _, _, allInputs⟩ := h M d
  exact ⟨V, C, K, fun x t lo hi => (allInputs x t lo hi).2⟩""",
    """#print axioms library_reads
#print axioms speedup_with_room
#print axioms SpeedupWithRoom.forget""",
    "end RamLinearTime",
])

mem_statement = edit(block(statements, "def InMemorySpeedup :", "/--"), [
    ("def InMemorySpeedup :", "def InMemorySpeedupWithRoom :"),
    positive,
    ("      (∀ y ∈ strings", "      MemoryRoom V.program x t m w ∧\n      (∀ y ∈ strings"),
])
mem_proof = edit(block(mem, "theorem inMemorySpeedup :", "end RamLinearTime"), [
    ("theorem inMemorySpeedup : InMemorySpeedup", "theorem inMemorySpeedup_with_room : InMemorySpeedupWithRoom"),
    constants,
    ("    rw [hy.1, Nat.mul_assoc]", """    rw [hy.1]
    refine Nat.le_trans ?_ (Nat.mul_le_mul_right m (Nat.le_succ (K * 5)))
    rw [Nat.mul_assoc]"""),
    ("  refine ⟨fun y hy u _ =>", room + """
  have fits : MemoryRoom M'.program x t m w := ⟨enough, timeFits, memory_reads _ enough timeFits⟩
  refine ⟨fits, fun y hy u _ =>"""),
])
write("FitsMemory", [
    "import RamLinearTime.InMemory.Speedup", notice, "namespace RamLinearTime",
    (here / "MemoryReads.lean.in").read_text(),
    """def MemoryRoom (p : InMemory.Program) (x : Input) (t m w : ℕ) : Prop :=
  x.length + m + 3 < 2 ^ w ∧ t < 2 ^ w ∧
  ∀ y ∈ strings (2 ^ w) m, ∀ u < 2 ^ w, MemoryReads p w x t u y""",
    mem_statement, "open InMemory in\n" + mem_proof,
    """theorem InMemorySpeedupWithRoom.forget (h : InMemorySpeedupWithRoom) : InMemorySpeedup := by
  intro M d det
  obtain ⟨V, C, K, _, _, clean, allInputs⟩ := h M d det
  exact ⟨V, C, K, clean, fun x t lo hi => (allInputs x t lo hi).2⟩""",
    """#print axioms memory_reads
#print axioms inMemorySpeedup_with_room
#print axioms InMemorySpeedupWithRoom.forget""",
    "end RamLinearTime",
])

# The independent width proofs use the very same witness conditions.
# FitsBridge and FitsMemoryBridge verify equivalence in Lean.
body = (here / "ThirdCell.lean").read_text()
assert block(statements, "    let w := V.wordLength", "/--") in body
first = (here / "FirstCell.lean").read_text()
assert block(statements, "      let w := (V.factor", "/--") in first
