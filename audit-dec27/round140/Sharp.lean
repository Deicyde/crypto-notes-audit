import Packets
import Mathlib.Data.Fintype.EquivFin

/-! Sharpness over the class actually quantified by Theorem 9.1(c). -/
noncomputable section
namespace Round140
open Finset AaronsonAmbainis Classical

def pointMass (m : ℕ) [NeZero m] : Law (Fin m) where
  ex f := f 0
  isAverage := ⟨Unit,inferInstance,fun _ => 1,fun _ => 0,by simp,by simp,by simp⟩

@[instance_reducible] def ordered (m h : ℕ) : LinearOrder (Path m h) :=
  let e := Fintype.equivFin (Path m h)
  LinearOrder.lift' e e.injective

theorem lose_one {m h : ℕ} [NeZero m] (hm : 2 ≤ m) (hh : 2 ≤ h) :
    optimum m h (h-1) = m+h-1 := by
  have hr : 0 < h-1 := by omega
  have e := gap (m:=m) (by omega) (show h-1 < h by omega) (schedule m h (h-1) hr)
  have upper : optimum m h (h-1) ≤ m+h-1 := by
    refine cheapest (by omega) hr le_rfl ⟨2 :: List.replicate (h-2) 1,?_,?_,?_⟩
    · simp; omega
    · simp; omega
    · simp [cost]; omega
  omega

theorem sharp_instance (A B q : ℕ) (hh : min A B ≤ q) (pos : 0 < min A B) :
    ∃ (Ω : ProductSpace) (K : Type) (_ : LinearOrder K) (_ : Finite K) (_ : Nonempty K)
      (a b : K → Ω → ℝ),
      (∀ k, SupportIsUnionOfSubcubes A (a k)) ∧ (∀ k, DegreeAtMost B (b k)) ∧
      HaveDisjointSupports a b ∧
      (∃ t : QueryTree Ω K, t.Separates a b ∧
        ∀ x, t.queries x ≤ min A B ∧ t.rounds x ≤ min A B) ∧
      ∀ t : QueryTree Ω K, t.Separates a b → (∀ x, t.queries x ≤ q) →
        ∃ x, min A B ≤ t.rounds x := by
  let h := min A B
  let m := q - h + 2
  have hm : 2 ≤ m := Nat.le_add_left _ _
  let _ : NeZero m := ⟨by omega⟩
  let p := pointMass m
  let ord : LinearOrder (Path m h) := ordered m h
  refine ⟨space h p,Path m h,ord,inferInstance,inferInstance,mark p,mark p,
    certificates p (min_le_left _ _),degree p (min_le_right _ _),disjoint p ord,?_,?_⟩
  · have e : optimum m h h = h := by
      simp [optimum,Nat.div_self (show 0 < h from pos),cost]
    obtain ⟨t,sep,bound⟩ := achievable p h h pos
    rw [e] at bound
    exact ⟨t,sep,bound⟩
  · intro t sep lim
    exact necessary hm sep lim (by unfold m h;omega)

theorem ab_instance (A B : ℕ) (ha : 0 < A) (hb : 0 < B) :
    ∃ (Ω : ProductSpace) (K : Type) (_ : LinearOrder K) (_ : Finite K) (_ : Nonempty K)
      (a b : K → Ω → ℝ),
      (∀ k, SupportIsUnionOfSubcubes A (a k)) ∧ (∀ k, DegreeAtMost B (b k)) ∧
      HaveDisjointSupports a b ∧
      (∃ t : QueryTree Ω K, t.Separates a b ∧
        ∀ x, t.queries x ≤ min A B ∧ t.rounds x ≤ min A B) ∧
      ∀ t : QueryTree Ω K, t.Separates a b → (∀ x, t.queries x ≤ A * B) →
        ∃ x, min A B ≤ t.rounds x := by
  exact sharp_instance A B (A*B)
    ((min_le_left A B).trans (Nat.le_mul_of_pos_right _ hb)) (lt_min ha hb)

#print axioms pointMass
#print axioms ordered
#print axioms lose_one
#print axioms sharp_instance
#print axioms ab_instance
end Round140
end
