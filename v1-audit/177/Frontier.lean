import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Ring.Nat

namespace Frontier
open Finset
variable {V ι : Type} [DecidableEq V]

/-- A pair is recorded with the even-layer vertex first, independent of
    its direction. A memory marks at most a quarter of its squared size. -/
theorem budget {a b h : ℕ} (bound : a+b ≤ h) : a*b ≤ h*h/4 := by
  have le : 4*(a*b) ≤ h*h := by
    have estimate := four_mul_le_sq_add a b
    rw [mul_assoc, sq] at estimate
    exact estimate.trans (Nat.mul_le_mul bound bound)
  omega

theorem unmarked (side : V → Prop) [DecidablePred side] (F : Finset ι)
    (memories : ι → Finset V) (candidates : Finset (V × V)) (h : ℕ)
    (small : ∀ i ∈ F, (memories i).card ≤ h)
    (apart : ∀ p ∈ candidates, side p.1 ∧ ¬side p.2)
    (many : F.card * (h*h/4) < candidates.card) :
    ∃ p ∈ candidates, ∀ i ∈ F, ¬ (p.1 ∈ memories i ∧ p.2 ∈ memories i) := by
  let marked := fun i => ((memories i).filter side) ×ˢ ((memories i).filter fun x => ¬side x)
  have count : (F.biUnion marked).card ≤ F.card * (h*h/4) := by
    apply card_biUnion_le_card_mul
    intro i hi
    dsimp [marked]
    rw [card_product]
    apply budget
    rw [card_filter_add_card_filter_not]
    exact small i hi
  obtain ⟨p,hp,away⟩ := exists_mem_notMem_of_card_lt_card (count.trans_lt many)
  refine ⟨p,hp,fun i hi both => away (mem_biUnion.mpr ⟨i,hi,?_⟩)⟩
  exact mem_product.mpr ⟨mem_filter.mpr ⟨both.1,(apart p hp).1⟩,
    mem_filter.mpr ⟨both.2,(apart p hp).2⟩⟩

/-- Conversely, a collection watching every transition of the chosen
    root path prevents simultaneous safety. -/
theorem path_obstruction (w : ℕ) (z : ℕ → ℤ)
    (first : z 0 = 0) (last : 0 < z (w+1))
    (same : ∀ i ≤ w, z i = z (i+1)) : False := by
  have zero (j : ℕ) (hj : j ≤ w+1) : z j = 0 := by
    induction j with
    | zero => exact first
    | succ j ih => rw [← same j (by omega)]; exact ih (by omega)
  exact (ne_of_gt last) (zero _ le_rfl)

#print axioms budget
#print axioms unmarked
#print axioms path_obstruction
end Frontier
