import Slice

/- The exponent in a HasOracleCircuit bound may depend on the input
   length. The circuit itself is chosen separately for every string. -/
noncomputable section
namespace Covers148
open Complexity Forrelation Shared

theorem constant (p : ℕ) (L : Lang) : Shallow p (fun _ => L) := by
  classical
  refine ⟨0,fun _ => 0,.const 0,fun x => ?_⟩
  refine ⟨Empty,inferInstance,Empty.elim,fun _ => decide (x ∈ L),
    by simp,(fun e => nomatch e),InSizeDepth.const _,fun _ => ?_⟩
  simp

theorem defeats_all_false (p : ℕ) :
    ¬ ∃ O : Lang, ∃ L : Lang, ∀ M : Machine, Shallow p M → M O ≠ L := by
  rintro ⟨O,L,h⟩
  exact h _ (constant p L) rfl

def canonical (M : Machine) : Machine :=
  fun O => {x | List.replicate x.length true ∈ M O}

theorem same_budget (p : ℕ) {M : Machine} (h : Shallow p M) : Shallow p (canonical M) := by
  obtain ⟨d,s,budget,circuit⟩ := h
  refine ⟨d,s,budget,fun x => ?_⟩
  have hx := circuit (List.replicate x.length true)
  rw [List.length_replicate] at hx
  exact hx

/-- One index i is selected for the whole language. A new selection for
    each string would provide no lower bound, even with just two indices. -/
theorem pointwise (p : ℕ) :
    ∃ M : Bool → Machine, (∀ b, Shallow p (M b)) ∧
      ∀ O L : Lang, ∀ x, ∃ b, (x ∈ M b O ↔ x ∈ L) := by
  refine ⟨fun b _ => {_x | b = true},fun _ => constant _ _,fun O L x => ?_⟩
  by_cases hx : x ∈ L
  · exact ⟨true,iff_of_true rfl hx⟩
  · exact ⟨false,iff_of_false (by simp) hx⟩

/-- If the family itself were allowed to change with the oracle, every
singleton-valued class would have a cover with a single index. -/
theorem late (p : ℕ) (F : Machine) (O : Lang) :
    ∃ (I : Type) (_ : Countable I) (M : I → Machine),
      (∀ i, Shallow p (M i)) ∧ ∀ L ∈ ({F O} : Set Lang), ∃ i, M i O = L := by
  refine ⟨Unit,inferInstance,fun _ _ => F O, fun _ => constant _ _, ?_⟩
  rintro _ rfl
  exact ⟨(),rfl⟩

/-- Here the countable family is fixed before O. One family-wide
diagonal witness suffices. The diagonal statement is an explicit premise. -/
theorem early (p : ℕ) (F : Machine)
    (diag : ∀ (I : Type) [Countable I] (M : I → Machine), (∀ i, Shallow p (M i)) →
      ∃ O, ∀ i, M i O ≠ F O) :
    ¬ ShallowClass p (fun O => {F O}) := by
  rintro ⟨I, inst, M, small, cover⟩
  obtain ⟨O,h⟩ := diag I M small
  obtain ⟨i,e⟩ := cover O (F O) rfl
  exact h i e

#print axioms late
#print axioms early
#print axioms constant
#print axioms defeats_all_false
#print axioms same_budget
#print axioms pointwise
end Covers148
