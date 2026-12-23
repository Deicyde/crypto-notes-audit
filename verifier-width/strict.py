"""Emit the strengthened automata declarations at the audited pin."""
import sys
import subprocess
from pathlib import Path

pin = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
root = Path(sys.argv[1]).resolve()
prefix = "notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/"

def segment(filename, start, stop):
    s = subprocess.check_output(["git","-C",str(root),"show",f"{pin}:{prefix}{filename}.lean"],text=True)
    return "\n".join(s.splitlines()[start-1:stop])

def once(s, before, after):
    assert s.count(before)==1, before
    return s.replace(before, after)

print("""import RamLinearTime.Automata

namespace RamLinearTime
open IncompleteDFA

def ValidAccept (x : Input) : Prop := ∀ i ∈ (decode x.entries).accepting, i < (decode x.entries).states
def StrictAutomata : Language := {x | x ∈ AutomatonReduction ∧ ValidAccept x}

theorem decided_valid {α : Type} {input : α → List ℕ} {x : α → Input}
    (hx : Listed input (fun a => (x a).length) fun a => (x a).entries) :
    Decided input (fun a => (x a).length) fun a => ValidAccept (x a) := by
  let l (a : α) := ((x a).entries.drop 5).take ((x a).entries.getD 4 0)
  have hl : Listed input (fun a => (x a).length) l := by const_time
  have index := within_index (input := input) (T := fun a => (x a).length)
  refine (decided_forall (N := fun a => (l a).length) hl.length (.of_le fun a => by simp [l])
    (fun a i => (l a).getD i 0 < (x a).entries.getD 1 0) (by const_time)).congr fun q => ?_
  change (∀ i ∈ l q.1, i < (x q.1).entries.getD 1 0) ↔ _
  constructor
  · intro h i hi
    simpa [hi] using h _ (List.getElem_mem hi)
  · intro h i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hi
    simpa [hj] using h j hj
""")
s = segment("Automata/Membership",175,189)
s = once(s, "automatonReduction_mem_NTIME : AutomatonReduction", "strict_mem_NTIME : StrictAutomata")
s = once(s, "(R := fun x r => ", "(R := fun x r => ValidAccept x ∧ ")
s = once(s, "    ((decided_wellFormed", "    ((decided_valid (x := Prod.fst) hx).and ((decided_wellFormed")
s = once(s, "a.1.two_le)))", "a.1.two_le))))")
s = once(s, "fun ⟨I, k, eq, reduces⟩", "fun ⟨⟨I, k, eq, reduces⟩, ok⟩")
s = once(s, "fun ⟨r, _, eq, labelled⟩ => ⟨_, _, eq, labelled.reducesTo⟩", "fun ⟨r, _, ok, eq, labelled⟩ => ⟨⟨_, _, eq, labelled.reducesTo⟩,ok⟩")
s = once(s, "by simp [strings, small], ?_", "by simp [strings, small], ok, ?_")
print(s)
s = segment("Automata",111,144)
s = once(s, "reduces_automatonReduction {L : Language}", "reduces_agreeing {L P : Language} (agree : ∀ E : Equations, E.input ∈ P ↔ E.input ∈ AutomatonReduction)")
s = once(s, "WordReduces L AutomatonReduction", "WordReduces L P")
s = once(s, "    refine .trans ?_", "    rw [agree]\n    refine .trans ?_")
print(s)
print("""
theorem hard_agreeing {P : Language} (agree : ∀ E : Equations, E.input ∈ P ↔ E.input ∈ AutomatonReduction) :
    ¬ Easy P := by
  obtain ⟨_, mem, hard⟩ := exists_hard
  exact fun easy => hard ((reduces_agreeing agree mem).eventuallyEasy easy)

theorem strict_naturalProblem : StrictAutomata ∈ (NTIME fun n => n) ∧ ¬ Easy StrictAutomata := by
  refine ⟨strict_mem_NTIME, hard_agreeing fun E => ⟨And.left, fun h => ⟨h,?_⟩⟩⟩
  unfold ValidAccept
  change ∀ i ∈ (decode ((E.constants+1) :: E.automaton.code)).accepting,
    i < (decode ((E.constants+1) :: E.automaton.code)).states
  rw [decode_code]
  simp

#print axioms strict_naturalProblem
#print axioms hard_agreeing
end RamLinearTime
""")
