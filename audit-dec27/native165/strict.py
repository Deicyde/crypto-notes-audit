"""Rebuild the strict-format reduction without importing either main theorem."""
from pathlib import Path
import hashlib,sys
here=Path(__file__).resolve().parent
data=Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(data).hexdigest()=='764b34e40a03cb00006a58de4e2324fe4325a5d7a77c73f6721f425619a55049'
p=data.decode().splitlines()
assert p[0]=='import RamLinearTime.Automata' and p[256].startswith('def StrictInput')
assert p[281].startswith('theorem reduces_strict') and p[308].strip()=='case fast =>'
# Preserve declarations and proof goals, quiet two unnecessary tactic lint failures.
assert 'simp [specific, newKey] <;> omega' in p[99]
assert 'Equations.uniqueDFA,Equations.automaton,' in p[231]
p[99]=p[99].replace('simp [specific, newKey] <;> omega','simp [specific, newKey]; omega')
p[231]=p[231].replace('Equations.uniqueDFA,Equations.automaton,','Equations.uniqueDFA,')
print('import Outcomes')
print('\n'.join(line for line in p[1:259] if not line.startswith('#print axioms')))
print("""
open Filter

def FromEquations (x : Input) : Prop := ∃ E : Equations, x = E.strictInput

theorem legitimate {x : Input} (h : FromEquations x) : StrictInput x := by
  obtain ⟨E,rfl⟩ := h
  exact ⟨_,_,rfl,E.unique_proper,E.unique_keys⟩

def LongReduction (L : Language) : Prop :=
  ∃ f : Input → Input, (∀ x, FromEquations (f x)) ∧ (∀ x, x.length ≤ (f x).length) ∧
    (∀ x, x ∈ L ↔ f x ∈ AutomatonReduction) ∧ Affords Input.length (fun x => (f x).length) ∧
    ∀ {α : Type} (z : α → Input), Listed (fun i => (z i).entries) (fun i => (z i).length)
      fun i => (f (z i)).entries

open Gadgets in
theorem reduces_long {L : Language} (mem : L ∈ NTIME fun n => n) : LongReduction L := by""")
print('\n'.join(p[282:294]))
print("""  refine ⟨fun x => (E x).strictInput, fun x => ⟨E x,rfl⟩, ?long, fun x => ?correct, ?short, ?fast⟩
  case long =>
    intro x
    change x.length ≤ (E x).uniqueDFA.code.length + 1
    rw [Equations.length_unique]
    have above : x.length < r x * r x := Nat.lt_of_add_left_lt (room' x)
    have lower : x.length ≤ (E x).constants := by
      change x.length ≤ (2 * r x + 1) * (2 * r x + 1)
      exact above.le.trans (Nat.mul_le_mul (by omega) (by omega))
    omega""")
print('\n'.join(p[295:309]))
print("""    intro α z
    have hx := listed_input (fun i => (z i).entries) (fun i => (z i).length)
    have hr : Computed (fun i => (z i).entries) (fun i => (z i).length) (fun i => r (z i)) :=
      (Computed.sqrt (f := fun i => B * (z i).length) (by const_time)
        ⟨B, fun _ => (Nat.sqrt_le_self _).trans (Nat.mul_le_mul_left B (Nat.le_succ _))⟩).add (ConstTime.const _ 1)
    exact (scheme checks.term).list_repeated_strict _ _ (by const_time)
      fun u _ hi => num_given (x := fun q => z q.1) hx hr hi u""")
print((here/'PromiseUse.lean').read_text().rstrip())
