import GroupDiameter.Sign
import Shared.Probability.Uniform

/-!
A directed-word test for note 196. Add just one odd permutation s of
order greater than two to the full alternating group. Its inverse costs
two positive factors although one inverse factor would suffice.
-/

noncomputable section
namespace GroupDiameter.Audit
open Equiv
open scoped Pointwise
variable {n : ℕ}

abbrev steps (s : Perm (Fin n)) : Set (Perm (Fin n)) :=
  insert s (alternatingGroup (Fin n) : Set (Perm (Fin n)))

theorem odd_not_even {g : Perm (Fin n)} (odd : sgn g = -1) :
    g ∉ alternatingGroup (Fin n) := by
  intro even
  linarith [sgn_of_even even]

theorem two_steps {s : Perm (Fin n)} (odd : sgn s = -1) (g : Perm (Fin n)) :
    ∃ a ∈ steps s, ∃ b ∈ alternatingGroup (Fin n), a * b = g := by
  by_cases h : g ∈ alternatingGroup (Fin n)
  · exact ⟨1,.inr (Subgroup.one_mem _),g,h,one_mul g⟩
  refine ⟨s,.inl rfl,s⁻¹ * g,?_,mul_inv_cancel_left s g⟩
  by_contra bad
  have minus := sgn_of_odd bad
  rw [sgn_mul,sgn_inv,odd,sgn_of_odd h] at minus
  norm_num at minus

theorem generates {s : Perm (Fin n)} (odd : sgn s = -1) :
    Subgroup.closure (steps s) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  obtain ⟨a,ha,b,hb,rfl⟩ := two_steps odd g
  exact Subgroup.mul_mem _ (Subgroup.subset_closure ha)
    (Subgroup.subset_closure (show b ∈ steps s from .inr hb))

theorem directed_bound {s : Perm (Fin n)} (odd : sgn s = -1) (g : Perm (Fin n)) :
    IsProductOfAtMost 2 (steps s) g := by
  obtain ⟨a,ha,b,hb,rfl⟩ := two_steps odd g
  refine ⟨2,by norm_num,?_⟩
  rw [pow_two]
  exact Set.mul_mem_mul ha (show b ∈ steps s from .inr hb)

theorem inverse_cost {s : Perm (Fin n)} (odd : sgn s = -1) (diff : s⁻¹ ≠ s) :
    ¬ IsProductOfAtMost 1 (steps s) s⁻¹ := by
  have out := odd_not_even (show sgn s⁻¹ = -1 by rw [sgn_inv,odd])
  rintro ⟨k,le,hk⟩
  have small : k ≤ 1 := by exact_mod_cast le
  interval_cases k
  · rw [pow_zero] at hk
    have eq : s⁻¹ = 1 := hk
    exact out (eq.symm ▸ Subgroup.one_mem _)
  · rw [pow_one] at hk
    exact hk.elim diff out

/-- A concrete four-cycle at all sizes, with its inverse a different element. -/
theorem witness (large : 4 ≤ n) : ∃ s : Perm (Fin n), sgn s = -1 ∧ s⁻¹ ≠ s := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,by omega⟩
  let d : Fin n := ⟨3,by omega⟩
  let s := swap a b * swap b c * swap c d
  refine ⟨s,?_,?_⟩
  · simp [s,sgn_mul,sgn,Perm.sign_swap,a,b,c,d]
  · intro eq
    have same := DFunLike.congr_fun eq a
    simp [s,Perm.mul_apply,swap_apply_def,a,b,c,d] at same

abbrev evenLaw (n : ℕ) := unifSubgroup (alternatingGroup (Fin n))

theorem even_support (g : Perm (Fin n)) :
    g ∈ (evenLaw n).support ↔ g ∈ alternatingGroup (Fin n) := by
  simp [evenLaw,unifSubgroup]

/-- This bundles the word-length test with the actual signed conclusion
of 1.4. Uniformity and the mixing test enter as explicit premises. -/
theorem sign_test (large : 4 ≤ n) (t : ℕ) (past : PastThreshold n t)
    (mix : Mixes (evenLaw n) t) (uniform : UniformUpToSign 0 (evenLaw n)) :
    ∃ s : Perm (Fin n), Subgroup.closure (steps s) = ⊤ ∧
      (↑(evenLaw n).support : Set (Perm (Fin n))) ⊆ insert 1 (steps s) ∧
      PastThreshold n t ∧ Mixes (evenLaw n) t ∧ UniformUpToSign 0 (evenLaw n) ∧
      s⁻¹ ∉ (evenLaw n).support ∧ (∃ a ∈ steps s, a⁻¹ * s⁻¹ ∈ (evenLaw n).support) ∧
      ¬ IsProductOfAtMost 1 (steps s) s⁻¹ ∧ (∀ g, IsProductOfAtMost 2 (steps s) g) := by
  obtain ⟨s,odd,diff⟩ := witness large
  have out : s⁻¹ ∉ (evenLaw n).support := (even_support _).not.mpr
    (odd_not_even (by rw [sgn_inv,odd]))
  refine ⟨s,generates odd,fun g h => .inr (.inr ((even_support g).mp h)),past,mix,uniform,
    out,?_,inverse_cost odd diff,directed_bound odd⟩
  have all (g : Perm (Fin n)) : g ∈ Subgroup.closure (steps s) := by rw [generates odd]; trivial
  obtain ⟨a,ha,found⟩ := uniform.near_support (by norm_num) (S := steps s)
    (fun g _ => all g) (.inr (all s⁻¹))
  rcases ha with rfl | h
  · simp only [inv_one,one_mul] at found
    exact (out found).elim
  · exact ⟨a,h,found⟩

#print axioms two_steps
#print axioms generates
#print axioms directed_bound
#print axioms inverse_cost
#print axioms witness
#print axioms even_support
#print axioms sign_test
end GroupDiameter.Audit
