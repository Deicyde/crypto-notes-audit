import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Basic.Real.Basic

namespace Signed
open Finset
variable {α : Type} [DecidableEq α]

/- Sum over the indicator of a monomial whose support is T. -/
noncomputable def term (T s : Finset α) : ℝ :=
  if T ⊆ s then (-1:ℝ)^s.card else 0

theorem cancel {B T : Finset α} (h : T ⊆ B) :
    ∑ s ∈ B.powerset, term T s = if T = B then (-1:ℝ)^B.card else 0 := by
  classical
  by_cases eq : T = B
  · subst T
    rw [ite_eq_left rfl, sum_eq_single B]
    · simp [term]
    · intro s hs ne
      exact ite_eq_right (fun h' => ne (Subset.antisymm (mem_powerset.mp hs) h'))
    · simp
  rw [ite_eq_right eq]
  obtain ⟨i, hi, hit⟩ := Set.not_subset.mp
    (show ¬ (B : Set α) ⊆ (T : Set α) from fun h' => eq (Subset.antisymm h h'))
  conv_lhs => rw [← insert_erase hi, sum_powerset_insert (notMem_erase i B)]
  rw [← sum_add_distrib]
  apply sum_eq_zero
  intro s hs
  have hsi : i ∉ s := fun a => notMem_erase i B (mem_powerset.mp hs a)
  have sub : T ⊆ insert i s ↔ T ⊆ s := by
    constructor
    · intro htt j hj
      rcases mem_insert.mp (htt hj) with rfl | hx
      · exact (hit hj).elim
      · exact hx
    · exact fun hx => Subset.trans hx (subset_insert i s)
  by_cases ht : T ⊆ s <;> simp [term, sub, ht, card_insert_of_notMem hsi, pow_succ]

/- The coefficient -(-1)^|s| is the prescribed sign on nonempty subsets. -/
theorem moment {B T : Finset α} (h : T ⊆ B) :
    ∑ s ∈ B.powerset.erase ∅, -term T s =
      (if T = ∅ then 1 else 0) - (if T = B then (-1:ℝ)^B.card else 0) := by
  have he : (∅ : Finset α) ∈ B.powerset := by simp
  rw [sum_neg_distrib, ← cancel h, ← sum_erase_add _ _ he]
  have hz : term T ∅ = if T = ∅ then 1 else 0 := by simp [term]
  rw [hz, add_comm, ← sub_sub, sub_self, zero_sub]
end Signed
#print axioms Signed.moment
