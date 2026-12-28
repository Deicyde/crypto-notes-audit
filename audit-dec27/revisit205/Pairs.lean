import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.CastCard
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A finite double count for the set-pairs inequality. -/
noncomputable section
namespace Revisit205
open Finset

def weight (a b : ℕ) : ℝ := 1 / ((a + b).choose a : ℝ)

theorem mass_step {a : ℕ} (b : ℕ) (ha : 0 < a) :
    (a : ℝ) * weight (a - 1) b = ((a : ℝ) + b) * weight a b := by
  have recu : (a+b) * ((a-1+b).choose (a-1)) = (a+b).choose a * a := by
    have h := Nat.add_one_mul_choose_eq (a-1+b) (a-1)
    rwa [show a-1+b+1 = a+b by omega, Nat.sub_add_cancel ha] at h
  have u : 0 < (((a-1+b).choose (a-1)) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right (a-1) b)
  have v : 0 < (((a+b).choose a) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right a b)
  unfold weight
  rw [mul_one_div, mul_one_div, div_eq_div_iff u.ne' v.ne', mul_comm (a : ℝ)]
  exact_mod_cast recu.symm

variable {α β : Type} [DecidableEq α]

theorem mass_row (U S Z : Finset α) (hs : S ⊆ U) (hz : Z ⊆ U)
    (dis : Disjoint S Z) (non : S.Nonempty) :
    (∑ x ∈ U, if x ∉ Z then weight #(S.erase x) #Z else 0) =
      (#U : ℝ) * weight #S #Z := by
  have step := mass_step #Z (card_pos.mpr non)
  have f (x : α) : (if x ∉ Z then weight #(S.erase x) #Z else 0) =
      weight #S #Z + (if x ∈ S then weight (#S - 1) #Z - weight #S #Z else 0) -
        (if x ∈ Z then weight #S #Z else 0) := by
    by_cases h : x ∈ S
    · simp [h, disjoint_left.mp dis h, card_erase_of_mem h]
    · by_cases j : x ∈ Z <;> simp [j, h]
  have fs : U.filter (· ∈ S) = S := by
    ext x
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hs h,h⟩⟩
  have fz : U.filter (· ∈ Z) = Z := by
    ext x
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hz h,h⟩⟩
  simp_rw [f]
  rw [sum_sub_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, fs, fz]
  simp only [sum_const, nsmul_eq_mul]
  linarith

theorem mass_pairs (U : Finset α) (I : Finset β) (S Z : β → Finset α)
    (inside : ∀ i ∈ I, S i ⊆ U ∧ Z i ⊆ U)
    (dis : ∀ i ∈ I, Disjoint (S i) (Z i))
    (cross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∃ x ∈ S i, x ∈ Z j) :
    (∑ i ∈ I, weight #(S i) #(Z i)) ≤ 1 := by
  classical
  induction U using Finset.strongInduction generalizing I S with
  | H U ih =>
    by_cases h : ∃ i ∈ I, S i = ∅
    · obtain ⟨i,hi,e⟩ := h
      have eq : I = {i} := by
        refine eq_singleton_iff_unique_mem.mpr ⟨hi,fun j hj => ?_⟩
        by_contra ne
        obtain ⟨x,hx,_⟩ := cross i hi j hj (Ne.symm ne)
        simp [e] at hx
      simp [eq,e,weight]
    have ne (i) (hi : i ∈ I) : (S i).Nonempty :=
      nonempty_iff_ne_empty.mpr fun h0 => h ⟨i,hi,h0⟩
    rcases I.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · simp
    have upos : (0 : ℝ) < #U := by
      exact_mod_cast card_pos.mpr ((ne i hi).mono (inside i hi).1)
    have one (x) (hx : x ∈ U) :
        (∑ j ∈ I, if x ∉ Z j then weight #((S j).erase x) #(Z j) else 0) ≤ 1 := by
      rw [← sum_filter]
      refine ih (U.erase x) (erase_ssubset hx) _ (fun j => (S j).erase x) ?_ ?_ ?_
      · intro j hj
        obtain ⟨jm,zj⟩ := mem_filter.mp hj
        exact ⟨erase_subset_erase _ (inside j jm).1, fun y hy =>
          mem_erase.mpr ⟨fun e => zj (e ▸ hy), (inside j jm).2 hy⟩⟩
      · intro j hj
        exact (dis j (mem_filter.mp hj).1).mono_left (erase_subset _ _)
      · intro j hj k hk neq
        obtain ⟨y,ys,yz⟩ := cross j (mem_filter.mp hj).1 k (mem_filter.mp hk).1 neq
        exact ⟨y,mem_erase.mpr ⟨fun e => (mem_filter.mp hk).2 (e ▸ yz),ys⟩,yz⟩
    apply le_of_mul_le_mul_left _ upos
    rw [mul_one, mul_sum]
    calc
      _ = ∑ j ∈ I, ∑ x ∈ U, if x ∉ Z j then weight #((S j).erase x) #(Z j) else 0 :=
        sum_congr rfl fun j hj => (mass_row U (S j) (Z j) (inside j hj).1 (inside j hj).2
          (dis j hj) (ne j hj)).symm
      _ ≤ _ := by
        rw [sum_comm]
        exact (sum_le_sum one).trans (by simp)

theorem count_pairs (U : Finset α) (I : Finset β) (S Z : β → Finset α) (q s : ℕ)
    (inside : ∀ i ∈ I, S i ⊆ U ∧ Z i ⊆ U)
    (dis : ∀ i ∈ I, Disjoint (S i) (Z i))
    (cross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∃ x ∈ S i, x ∈ Z j)
    (sizes : ∀ i ∈ I, #(S i) ≤ q ∧ #(Z i) ≤ s) :
    #I ≤ (q+s).choose q := by
  have h := mass_pairs U I S Z inside dis cross
  have low : (#I : ℝ) * weight q s ≤ 1 := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun i hi => ?_).trans h
    unfold weight
    apply one_div_le_one_div_of_le
    · exact_mod_cast Nat.choose_pos (Nat.le_add_right #(S i) #(Z i))
    · obtain ⟨a,b⟩ := sizes i hi
      apply Nat.cast_le.mpr
      calc
        _ ≤ (#(S i)+s).choose #(S i) := Nat.choose_le_choose _ (Nat.add_le_add_left b _)
        _ ≤ _ := by
          rw [Nat.choose_symm_add, Nat.choose_symm_add (a := q)]
          exact Nat.choose_le_choose _ (Nat.add_le_add_right a _)
  have pos : (0 : ℝ) < (q+s).choose q := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right q s)
  rw [weight, mul_one_div, div_le_iff₀ pos, one_mul] at low
  exact_mod_cast low

#print axioms mass_step
#print axioms mass_row
#print axioms mass_pairs
#print axioms count_pairs
end Revisit205
