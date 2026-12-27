import Sparse
import SizeDepth.Statements

/-!
Check the direction of the promise implication in finding 92.
Only the prefix and clause width are constrained by the remark after
Lemma 9.2. No fixed first quantifier or padding convention is imposed
on the candidate solver here. It may even miss a finite initial segment.
-/

namespace SizeDepth.Strict.Audit
open Complexity Shared
open Classical

def PaperInputs (x : List Bool) : Prop :=
  ∃ Φ : QuantifiedFormula, Φ.IsClosed ∧ (∀ D ∈ Φ.2, D.length ≤ 3) ∧
    Φ.1.IsChain (fun p q => p.1 ≠ q.1) ∧ encode Φ = x

theorem from_sparse {x : List Bool} (h : Sparse x) : PaperInputs x := by
  obtain ⟨Φ,closed,short,_,alt,eq⟩ := h.1.1
  exact ⟨Φ,closed,short,alt,eq⟩

/-- No time bound, halting or even a correct answer is required outside
the tested inputs. At each promised input allow a different observation
time for the first output bit. -/
theorem no_first_bit {ε : ℝ} (pos : 0 < ε) (small : ε < 1 / 3)
    (P : TuringMachine) (M C : ℕ) :
    ¬ ∀ x : List Bool, PaperInputs x → M ≤ x.length →
      ∃ t ≤ C * power (4 / 3 - ε) x.length + C,
        (P.run x t).output.head? = some (decide (x ∈ QBF)) := by
  intro good
  obtain ⟨x,hx,large,wrong⟩ := sparse_first_bit_errors pos small P M C
  obtain ⟨t,early,bit⟩ := good x (from_sparse hx) large
  exact wrong t early bit

/-- A total language may differ arbitrarily off the promised inputs
and even on finitely many lengths inside the promise. -/
theorem any_completion {ε : ℝ} (pos : 0 < ε) (small : ε < 1 / 3)
    (M : ℕ) {L : Lang}
    (agrees : ∀ x : List Bool, PaperInputs x → M ≤ x.length → (x ∈ L ↔ x ∈ QBF)) :
    L ∉ DTIME (power (4 / 3 - ε)) := by
  rintro ⟨P,C,good⟩
  apply no_first_bit pos small P M C
  intro x hx large
  refine ⟨_,le_rfl,?_⟩
  rw [(good x).2]
  have e := propext (agrees x hx large)
  simp [e]

/-- Recover the numbered multitape conclusion without importing its proof
as a premise. The dependency is the separate audit proof for sparse inputs. -/
theorem numbered : QBFLowerBound := by
  intro ε pos small
  exact any_completion pos small 0 (fun _ _ _ => Iff.rfl)

/-- The RAM output is required to remain correct from the deadline onward.
The witness to failure can be strictly later than the deadline. -/
theorem no_stable_ram {ε : ℝ} (pos : 0 < ε) (small : ε < 1 / 3)
    (R : RAM) (uniform : R.IsUniform) (w k : ℕ → ℕ) (fits : RAM.InputFits w k)
    (short : ExponentAtMost w 0) (M C : ℕ) :
    ¬ ∀ x : List Bool, PaperInputs x → M ≤ x.length →
      ∀ t ≥ C * power (4 / 3 - ε) x.length + C,
        ((R.run (w x.length) (k x.length) x t).1.val.val % 2 = 1 ↔ x ∈ QBF) := by
  intro good
  obtain ⟨x,hx,_,large,_,t,late,wrong⟩ := sparse_ram_errors pos small uniform fits short M C
  exact wrong (good x (from_sparse hx) large t late)

theorem numbered_ram : RAMLowerBound := by
  intro ε pos small R uniform w k fits short _
  rintro ⟨C,good⟩
  exact no_stable_ram pos small R uniform w k fits short 0 C (fun x _ _ => good x)

#print axioms from_sparse
#print axioms no_first_bit
#print axioms any_completion
#print axioms numbered
#print axioms no_stable_ram
#print axioms numbered_ram
end SizeDepth.Strict.Audit
