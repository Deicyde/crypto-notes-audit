import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-! Exact integer counts for splitting a rank table over two parity classes.
No condition on the sizes of the classes is needed. -/

namespace Rank208.Split
open Finset

variable {X : Type*} [Fintype X] {R k : ℕ}

private theorem capacity [DecidableEq X] (s : Finset X) (m : ℕ) :
    (∑ x, if x ∈ s then m else 0) = s.card * m := by
  rw [← sum_filter]
  simp

/-- Split column sums into R Boolean rows of exactly k ones each.
A row must include every saturated column and may use only positive columns. -/
theorem rows (v : X → ℕ) (bound : ∀ x, v x ≤ R) (total : ∑ x, v x = k * R) :
    ∃ g : Fin R → X → Bool, (∀ i, ∑ x, (g i x).toNat = k) ∧
      ∀ x, ∑ i, (g i x).toNat = v x := by
  classical
  induction R generalizing v with
  | zero =>
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun x => ?_⟩
    simp [Nat.eq_zero_of_le_zero (bound x)]
  | succ R ih =>
    let full := univ.filter fun x => v x = R+1
    let live := univ.filter fun x => 0 < v x
    have hf (x) : x ∈ full ↔ v x = R+1 := by simp [full]
    have hl (x) : x ∈ live ↔ 0 < v x := by simp [live]
    have sub : full ⊆ live := fun x h => (hl x).mpr ((hf x).mp h ▸ Nat.succ_pos R)
    have small : full.card ≤ k := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos R)
      rw [← total, ← capacity]
      apply sum_le_sum
      intro x _
      split
      · exact ((hf x).mp (by assumption)).ge
      · exact Nat.zero_le _
    have large : k ≤ live.card := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos R)
      rw [← total, ← capacity]
      apply sum_le_sum
      intro x _
      split
      · exact bound x
      · exact Nat.le_of_not_gt (fun hx => by exact (by assumption : x ∉ live) ((hl x).mpr hx))
    obtain ⟨s, forced, allowed, size⟩ := exists_subsuperset_card_eq sub small large
    let b := fun x => decide (x ∈ s)
    let w := fun x => v x - (b x).toNat
    have peel (x) : (b x).toNat + w x = v x ∧ w x ≤ R := by
      by_cases h : x ∈ s
      · have pos := (hl x).mp (allowed h)
        simp only [w, b, decide_eq_true h, Bool.toNat_true]
        have := bound x
        omega
      · have lt : v x ≠ R+1 := fun eq => h (forced ((hf x).mpr eq))
        simp only [w, b, decide_eq_false h, Bool.toNat_false]
        have := bound x
        omega
    have ones : ∑ x, (b x).toNat = k := by
      rw [← size, ← Nat.mul_one s.card, ← capacity]
      apply sum_congr rfl
      intro x _
      by_cases h : x ∈ s <;> simp [b,h]
    have remaining : ∑ x, w x = k * R := by
      have eq : (∑ x, ((b x).toNat + w x)) = ∑ x, v x :=
        sum_congr rfl fun x _ => (peel x).1
      rw [sum_add_distrib, ones, total, Nat.mul_succ] at eq
      omega
    obtain ⟨g, line, col⟩ := ih w (fun x => (peel x).2) remaining
    refine ⟨Fin.cons b g, ?_, fun x => ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero] using ones
      · simpa only [Fin.cons_succ] using line j
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, col, (peel x).1]

def balanced (p : X → Bool) (v : X → ℕ) : Prop :=
  (∑ x, if p x then v x else 0) = ∑ x, if p x then 0 else v x

private theorem complement (p : X → Bool) (v : X → ℕ) (bound : ∀ x, v x ≤ R) :
    balanced p v ↔
      (∑ x, if p x then R - v x else v x) = (univ.filter fun x => p x).card * R := by
  have eq : (∑ x, if p x then R - v x else v x) + (∑ x, if p x then v x else 0) =
      (∑ x, if p x then R else 0) + ∑ x, if p x then 0 else v x := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    have := bound x
    cases p x <;> simp
    omega
  rw [← sum_filter (fun x => p x = true) (fun _ => R), sum_const, smul_eq_mul] at eq
  unfold balanced
  omega

/-- An integer table in [0,R] with equal totals on the two parity classes
    is a sum of exactly R Boolean tables with the same balance condition. -/
theorem split_balanced (p : X → Bool) (r : X → ℕ) (bound : ∀ x, r x ≤ R)
    (same : balanced p r) :
    ∃ f : Fin R → X → Bool, (∀ i, balanced p fun x => (f i x).toNat) ∧
      ∀ x, ∑ i, (f i x).toNat = r x := by
  have cap (x : X) : (if p x then R - r x else r x) ≤ R := by
    split
    · exact Nat.sub_le _ _
    · exact bound x
  obtain ⟨g, line, col⟩ := rows _ cap ((complement p r bound).mp same)
  let f := fun i x => if p x then !(g i x) else g i x
  have one (i x) : (f i x).toNat ≤ 1 := by cases f i x <;> decide
  refine ⟨f, fun i => ?_, fun x => ?_⟩
  · apply (complement p _ (one i)).mpr
    rw [Nat.mul_one, ← line i]
    apply sum_congr rfl
    intro x _
    unfold f
    cases p x <;> cases g i x <;> rfl
  · have h := col x
    cases hp : p x with
    | false => simpa only [f, hp, Bool.false_eq_true, ↓reduceIte] using h
    | true =>
      have eq : (∑ i, (f i x).toNat) + (∑ i, (g i x).toNat) = R := by
        rw [← sum_add_distrib]
        have pairs (i) : (f i x).toNat + (g i x).toNat = 1 := by
          unfold f
          rw [hp]
          cases g i x <;> rfl
        simp only [pairs, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      simp only [hp, ↓reduceIte] at h
      have := bound x
      omega

end Rank208.Split

#print axioms Rank208.Split.rows
#print axioms Rank208.Split.split_balanced
