import Mathlib.Algebra.Module.BigOperators
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

open Finset
namespace Raise

variable {R M ι : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [DecidableEq ι]

/-- Local change of basis for the two possible denominators at one index. -/
theorem pair (α β : R) (x y : M) :
    β • (x-y) - α • (y-x) = (α + β) • (x-y) := by
  rw [← neg_sub x y, smul_neg, sub_neg_eq_add, add_smul, add_comm]

/-- If the scalar p works, every multiple of p works. -/
theorem enlarge {p q : R} (W : Submodule R M) {v : M}
    (h : p • v ∈ W) (d : p ∣ q) : q • v ∈ W := by
  obtain ⟨t, rfl⟩ := d
  rw [mul_comm, mul_smul]
  exact W.smul_mem _ h

/-- Induction over strict supersets. A pivot need only be used once, even
if a larger set can be reached by several chains. -/
theorem eliminate (L : Finset ι) (p : Finset ι → R) (b : ι → R)
    (v : Finset ι → M) (W : Submodule R M)
    (step : ∀ s ⊆ L, p s • v s + ∑ i ∈ L \ s, b i • v (insert i s) ∈ W)
    (s : Finset ι) (hs : s ⊆ L) :
    (∏ t ∈ L.powerset with s ⊆ t, p t) • v s ∈ W := by
  classical
  let U := L.powerset.filter fun t => s ⊆ t
  have h0 : s ∈ U := mem_filter.mpr ⟨mem_powerset.mpr hs, Subset.rfl⟩
  let q := ∏ t ∈ U.erase s, p t
  have hj : ∀ i ∈ L \ s, q • v (insert i s) ∈ W := by
    intro i hi
    obtain ⟨il, is⟩ := mem_sdiff.mp hi
    have ht : insert i s ⊆ L := insert_subset il hs
    have ih := eliminate L p b v W step (insert i s) ht
    refine enlarge W ih (prod_dvd_prod_of_subset _ _ _ ?_)
    intro t h
    obtain ⟨hl, hh⟩ := mem_filter.mp h
    refine mem_erase.mpr ⟨?_, mem_filter.mpr ⟨hl, (subset_insert _ _).trans hh⟩⟩
    rintro rfl
    exact is (hh (mem_insert_self _ _))
  have hsum : q • (∑ i ∈ L \ s, b i • v (insert i s)) ∈ W := by
    rw [Finset.smul_sum]
    apply W.sum_mem
    intro i hi
    rw [smul_comm]
    exact W.smul_mem _ (hj i hi)
  have good := W.sub_mem (W.smul_mem q (step s hs)) hsum
  rw [smul_add, add_sub_cancel_right, ← mul_smul] at good
  rw [← prod_erase_mul U p h0]
  exact good
termination_by L.card - s.card
decreasing_by
  have h1 := card_lt_card (ssubset_insert is)
  have h2 := card_le_card ht
  omega

theorem all_sets (L : Finset ι) (p : Finset ι → R) (b : ι → R)
    (v : Finset ι → M) (W : Submodule R M)
    (step : ∀ s ⊆ L, p s • v s + ∑ i ∈ L \ s, b i • v (insert i s) ∈ W)
    (s : Finset ι) (hs : s ⊆ L) :
    (∏ t ∈ L.powerset, p t) • v s ∈ W :=
  enlarge W (eliminate L p b v W step s hs)
    (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _))

#print axioms pair
#print axioms enlarge
#print axioms eliminate
#print axioms all_sets

end Raise
