import Halves
import Signs

/- Change the modulus with the input length, separating the two allowed
   weights by a large distance. This is a test of a possible uniform reading. -/
noncomputable section
namespace Audit151
open Majority Finset

theorem sparse_threshold (n t k : ℕ) (hn : n ≤ 16 ^ t) (hk : k ≤ t + 1) :
    L (zeros (univ : Finset (Fin n)) k) ≤ 203 ^ t := by
  have size : #(univ : Finset (Fin n)) ≤ 2 ^ (4 * t) := by
    rw [card_univ, Fintype.card_fin, pow_mul]
    exact hn
  have small : charge k ≤ 4 ^ t := by
    cases k with
    | zero => exact Nat.zero_le _
    | succ k => exact Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ_iff.1 hk)
  refine Nat.le_of_mul_le_mul_left ((balanced _ _ size k).trans ?_) (by positivity)
  calc
    8 ^ (4*t) * charge k ≤ 8 ^ (4*t) * 4 ^ t := Nat.mul_le_mul_left _ small
    _ ≤ 3 ^ (4*t) * 203 ^ t := by
      rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow]
      exact Nat.pow_le_pow_left (by decide) t

theorem two_values {n s : ℕ} (near : 2*s < n) :
    divisible n (n-s) = fun x =>
      divisible n (n+1) x || (zeros univ s x && !(zeros univ (s+1) x)) := by
  funext x
  have count : ones x + #{i | x i ≠ true} = n := by
    rw [ones_eq_card, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  have only : n + 1 ∣ ones x ↔ ones x = 0 := by
    constructor
    · intro dvd
      by_contra ne
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero ne) dvd
      omega
    · intro h; simp [h]
  apply Bool.eq_iff_iff.2
  simp only [divisible, zeros, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, only]
  constructor
  · intro dvd
    by_cases h : ones x = 0
    · exact .inl h
    · have := Nat.eq_of_dvd_of_lt_two_mul h dvd (by omega)
      exact .inr (by omega)
  · rintro (h | ⟨h, h'⟩)
    · simp [h]
    · rw [show ones x = n-s by omega]

theorem estimate (n t s : ℕ) (hn : n ≤ 16^t) (hs : s ≤ t) (near : 2 * s < n) :
    L (divisible n (n-s)) ≤ n + 2 * 203^t := by
  rw [two_values near]
  refine (either _ _).trans (Nat.add_le_add (L_divisible_gt _ _ (Nat.lt_succ_self _)).le ?_)
  rw [two_mul]
  refine (combine _ _).trans (Nat.add_le_add (sparse_threshold n t s hn (by omega)) ?_)
  rw [opposite]
  exact sparse_threshold n t (s+1) hn (by omega)

theorem room_for_zeros (u : ℕ) : 2 * u < 16 ^ u := by
  induction u with
  | zero => decide
  | succ u ih => rw [pow_succ]; omega

theorem upper (t s : ℕ) (_ht : 1 ≤ t) (hs : s ≤ t) :
    L (divisible (16^t) (16^t - s)) ≤ 16^t + 2 * 203^t :=
  estimate _ _ _ le_rfl hs ((Nat.mul_le_mul_left _ hs).trans_lt (room_for_zeros t))

theorem upperAll (n s : ℕ) (hn : 1 ≤ n) (hs : s ≤ Nat.log 16 n) :
    L (divisible n (n-s)) ≤ n + 2 * 203^(Nat.log 16 n+1) := by
  refine estimate _ _ _ (Nat.lt_pow_succ_log_self (by decide) n).le (by omega) ?_
  exact (Nat.mul_le_mul_left _ hs).trans_lt
    ((room_for_zeros _).trans_le (Nat.pow_log_le_self _ (by omega)))

#print axioms sparse_threshold
#print axioms two_values
#print axioms estimate
#print axioms upper
#print axioms upperAll
end Audit151
end
