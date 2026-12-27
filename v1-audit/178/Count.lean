import Shared.Complexity.PolyTime.Calculus.Loop

namespace BranchAudit
open Complexity

theorem list_size {α : Type} [Coded α] (s : List α) :
    s.length + 1 ≤ (enc s).size := by
  induction s with
  | nil => exact le_rfl
  | cons a l ih =>
    change l.length + 1 + 1 ≤ (enc a).size + (enc l).size + 1
    omega

theorem explicit_size {α : Type} [Coded α] (R : Finset α) :
    R.card + 1 ≤ (enc R).size := by
  change R.card + 1 ≤ (enc (sorted R)).size
  simpa only [length_sorted] using list_size (sorted R)

/-- The partial representatives have size at most the index. When within
    the cutoff, they form a full transversal, with size equal to the index. -/
theorem order_probe {n B order : ℕ} (R : Finset (Equiv.Perm (Fin n)))
    (partial_le : R.card ≤ order) (full : R.card ≤ B → R.card = order)
    (small : order ≤ B) :
    R.card = order ∧ order + 1 ≤ (enc R).size := by
  have h := full (partial_le.trans small)
  exact ⟨h, h ▸ explicit_size R⟩

#print axioms explicit_size
#print axioms order_probe
end BranchAudit
