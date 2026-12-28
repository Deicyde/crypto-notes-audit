noncomputable section
namespace TractableCSP.PathTest
open Finset Classical

variable {V D R : Type} [Fintype V] [DecidableEq V] [CommRing R]
  {T : Finset V} {y : Partial V D} {k : ℕ}

def alt (T : Finset V) (g : Finset V → V → D) (y : Partial V D) : R :=
  ∑ S ∈ T.powerset, if Contains (g S) y then (-1 : R)^S.card else 0

def raw (a b : D) (S : Finset V) (v : V) := if v ∈ S then b else a

/-- If any leaf is unobserved, pair subsets differing at that leaf. -/
theorem cancel (a b : D) (miss : ¬ T ⊆ vars y) :
    alt T (raw a b) y = (0 : R) := by
  obtain ⟨v,hv,out⟩ := Finset.not_subset.mp miss
  unfold alt
  rw [← insert_erase hv, sum_powerset_insert (notMem_erase v T), ← sum_add_distrib]
  apply sum_eq_zero
  intro S sub
  have nv : v ∉ S := fun h => notMem_erase v T (mem_powerset.mp sub h)
  have eq (w) (hw : w ∈ vars y) : raw a b (insert v S) w = raw a b S w := by
    have ne : w ≠ v := by rintro rfl; exact out hw
    simp [raw, ne]
  have same : Contains (raw a b (insert v S)) y ↔ Contains (raw a b S) y :=
    forall₂_congr fun w hw => by rw [eq w hw]
  rw [same, card_insert_of_notMem nv, pow_succ]
  split <;> simp

variable (a b : D) (T : Finset V) (g : Finset V → V → D)

def target : Partial V D := tupleOn T (g ∅)

def weight (y : Partial V D) : R :=
  (if Contains (g ∅) y then 1 else 0) + alt T (raw a b) y - alt T g y

variable (cube : ∀ S ⊆ T, ∀ v ∈ T, g S v = raw a b S v)

include cube in
theorem on_leaves (scope : vars y = T) :
    weight a b T g y = if y = target T g then (1 : R) else 0 := by
  have cancel' : (alt T g y : R) = alt T (raw a b) y := by
    apply sum_congr rfl
    intro S h
    have same : Contains (g S) y ↔ Contains (raw a b S) y :=
      forall₂_congr fun v hv => by rw [cube S (mem_powerset.mp h) v (scope ▸ hv)]
    rw [same]
  rw [weight, cancel', add_sub_cancel_right, contains_iff, scope, target, show tupleOn T (g ∅) = y ↔ y = tupleOn T (g ∅) from eq_comm]
  split_ifs <;> rfl

variable [Fintype D]

theorem coherent : FitTogether k (weight a b T g : Partial V D → R) := by
  have fit (f : Finset V → V → D) : FitTogether k (alt T f : Partial V D → R) := by
    intro z v h free
    unfold alt
    rw [sum_comm]
    exact sum_congr rfl fun S _ => fitTogether_single (f S) ((-1 : R)^S.card) z v h free
  intro z v h free
  unfold weight
  rw [sum_sub_distrib,sum_add_distrib,fit g z v h free,fit (raw a b) z v h free]
  rw [fitTogether_single (g ∅) (1 : R) z v h free]

include cube in
theorem fixing (Z : Set (Partial V D)) (hz : target T g ∈ Z)
    (keep : ∀ S ⊆ T, S ≠ ∅ → ∀ z : Partial V D, (vars z).card ≤ T.card → Contains (g S) z → z ∈ Z) :
    Extendable R T.card Z (target T g) := by
  refine ⟨weight a b T g, coherent a b T g, ?_, ?_, ?_⟩
  · intro z small outside
    by_cases has : T ⊆ vars z
    · rw [on_leaves a b T g cube (eq_of_subset_of_card_le has small).symm]
      rw [ite_eq_right (show z ≠ target T g from fun e => outside (e.symm ▸ hz))]
    · have only : (alt T g z : R) = if Contains (g ∅) z then 1 else 0 := by
        unfold alt
        rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset T))]
        · simp
        · intro S sub ne
          exact ite_eq_right fun h => outside (keep S (mem_powerset.mp sub) ne z small h)
      rw [weight, cancel a b has, only, add_zero, sub_self]
  · rw [on_leaves a b T g cube (by simp [target]), ite_eq_left rfl]
  · intro z same ne
    rw [on_leaves a b T g cube (by simpa [target] using same), ite_eq_right ne]

#print axioms cancel
#print axioms on_leaves
#print axioms coherent
#print axioms fixing
end TractableCSP.PathTest
end
