import Majority.Background.FormulaSize

/- A threshold for a small number of missing ones. All sizes below count
literal occurrences in the note's ordinary De Morgan formula model. -/
noncomputable section
namespace Audit151
open Majority Complexity Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem combine (f g : BoolFn ι) : L (fun x => f x && g x) ≤ L f + L g := by
  exact_mod_cast isMeasure_L.and_le f g

theorem either (f g : BoolFn ι) : L (fun x => f x || g x) ≤ L f + L g := by
  exact_mod_cast isMeasure_L.or_le f g

theorem opposite (f : BoolFn ι) : L (fun x => !f x) = L f := by
  exact_mod_cast isMeasure_L.not f

theorem fixed (b : Bool) : L (fun _ : ι → Bool => b) = 0 := by
  exact_mod_cast (isMeasure_L (ι := ι)).const b

theorem any_le (s : Finset ℕ) (f : ℕ → BoolFn ι) :
    L (fun x => decide (∃ i ∈ s, f i x = true)) ≤ ∑ i ∈ s, L (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [fixed]
  | @insert i s hi ih =>
    have eq : (fun x => decide (∃ j ∈ insert i s, f j x = true)) =
        fun x => f i x || decide (∃ j ∈ s, f j x = true) := by
      funext x
      apply Bool.eq_iff_iff.2
      simp
    rw [eq, sum_insert hi]
    exact (either _ _).trans (Nat.add_le_add_left ih _)

def zeros (S : Finset ι) (k : ℕ) : BoolFn ι := fun x => decide (k ≤ #{i ∈ S | x i ≠ true})

def someBranch (s : Finset ℕ) (f : ℕ → BoolFn ι) : BoolFn ι :=
  fun x => decide (∃ i ∈ s, f i x = true)

theorem split_cost (A B : Finset ι) (disj : Disjoint A B) (k : ℕ) :
    L (zeros (A ∪ B) k) ≤ ∑ i ∈ range (k + 1), (L (zeros A i) + L (zeros B (k - i))) := by
  let f (i : ℕ) : BoolFn ι := fun x => zeros A i x && zeros B (k - i) x
  have eq : zeros (A ∪ B) k = someBranch (range (k+1)) f := by
    funext x
    apply Bool.eq_iff_iff.2
    simp only [someBranch, zeros, f, decide_eq_true_eq, Bool.and_eq_true, mem_range, filter_union,
      card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) disj)]
    constructor
    · intro h
      exact ⟨k - #{i ∈ B | x i ≠ true}, by omega, by omega, by omega⟩
    · rintro ⟨i, _, left, right⟩
      omega
  rw [eq]
  exact (any_le _ f).trans (sum_le_sum fun i _ => combine (zeros A i) (zeros B (k - i)))

/-- Charge 0 for the vacuous threshold and 4^(k-1) for each positive one. -/
def charge : ℕ → ℕ
  | 0 => 0
  | k + 1 => 4 ^ k

theorem charges (k : ℕ) : 3 * ∑ i ∈ range (k+1), charge i ≤ 4 * charge k := by
  have h (j : ℕ) : 3 * ∑ i ∈ range (j+1), charge i + 1 = 4 ^ j := by
    induction j with
    | zero => simp [charge]
    | succ j ih => rw [sum_range_succ, charge, pow_succ]; omega
  cases k with
  | zero => simp [charge]
  | succ k => have := h (k+1); rw [pow_succ] at this; rw [charge]; omega

theorem singleton_cost (i : ι) (k : ℕ) : L (zeros {i} k) ≤ charge k := by
  match k with
  | 0 =>
    have e : zeros {i} 0 = fun _ => true := by funext x; simp [zeros]
    rw [e, fixed]; exact Nat.zero_le _
  | 1 =>
    have e : zeros {i} 1 = fun x => !x i := by
      funext x; cases hx : x i <;> simp [zeros, filter_singleton, hx]
    rw [e, opposite (fun x => x i)]
    exact L_variable i
  | k + 2 =>
    have e : zeros {i} (k+2) = fun _ => false := by
      funext x; cases hx : x i <;> simp [zeros, filter_singleton, hx]
    rw [e, fixed]; exact Nat.zero_le _

theorem balanced (d : ℕ) (S : Finset ι) (hS : #S ≤ 2 ^ d) (k : ℕ) :
    3 ^ d * L (zeros S k) ≤ 8 ^ d * charge k := by
  induction d generalizing S k with
  | zero =>
    by_cases empty : S = ∅
    · subst S
      have e : zeros (∅ : Finset ι) k = fun _ => decide (k ≤ 0) := by funext x; simp [zeros]
      rw [e, fixed, mul_zero]; exact Nat.zero_le _
    have card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 empty)
    obtain ⟨i, rfl⟩ := card_eq_one.1 (show #S = 1 by rw [pow_zero] at hS; omega)
    simpa using singleton_cost i k
  | succ d ih =>
    rw [pow_succ] at hS
    obtain ⟨A, sub, hA⟩ := exists_subset_card_eq (s := S) (n := min #S (2 ^ d)) (min_le_left ..)
    let B := S \ A
    have hB : #B ≤ 2 ^ d := by unfold B; rw [card_sdiff_of_subset sub]; omega
    have disj : Disjoint A B := disjoint_sdiff_self_right
    have h := split_cost A B disj k
    rw [show A ∪ B = S from union_sdiff_of_subset sub] at h
    have cost : 3 ^ d * L (zeros S k) ≤
        8 ^ d * (∑ i ∈ range (k+1), charge i + ∑ i ∈ range (k+1), charge i) := by
      refine (Nat.mul_le_mul_left _ h).trans ?_
      rw (occs := .pos [2]) [← sum_range_reflect charge (k+1)]
      rw [← sum_add_distrib, mul_sum, mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [mul_add, mul_add, Nat.add_sub_cancel]
      exact Nat.add_le_add (ih A (by omega) i) (ih B hB (k-i))
    rw [pow_succ, pow_succ]
    have bound := Nat.mul_le_mul_left (8 ^ d) (charges k)
    nlinarith only [cost, bound]

#print axioms any_le
#print axioms split_cost
#print axioms charges
#print axioms singleton_cost
#print axioms balanced
end Audit151
end
