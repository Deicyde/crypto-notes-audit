import Std

namespace Fallback156

/-- Degree-six Taylor polynomial at x/y, multiplied by 720*y^6. -/
def taylor6 (x y : Nat) : Nat :=
  720 * y^6 + 720 * x * y^5 + 360 * x^2 * y^4 + 120 * x^3 * y^3 +
  30 * x^4 * y^2 + 6 * x^5 * y + x^6

theorem constants :
    2 * 144 * 3^2 * 50 = 81 * 40^2 ∧
    2 * 144 * 11^2 * 50 = 121 * 120^2 ∧
    2 * 144 = 8 * 6^2 ∧
    5 * 720 * 50^6 < taylor6 81 50 ∧
    11 * 720 * 50^6 < taylor6 121 50 ∧
    16 * 720 < taylor6 8 1 ∧
    16 * 61^144 * 4^24 < 60^144 * 5^24 := by decide

/-- For C coin strings, if exactly a yield D=1 and a yield D=−1,
    the numerator of the moment at 5/4 over 20C is 25a+16a+20(C−2a). -/
theorem noMoment {c a : Nat} (few : 3 * a ≤ c) :
    3 * (25 * a + 16 * a + 20 * (c - 2 * a)) ≤ 61 * c := by omega

theorem sampleCounts (ell : Nat) :
    let n := ell + 2
    let w := 2^(ell+1) - 1
    6 * (12 * (2 * ell + 4)) = 144 * n ∧ 12 * (2 * ell + 4) = 24 * n ∧
    2 * w ≤ 2^n ∧ w + 1 ≤ 2^n ∧ 2^ell ≤ 2^n := by
  dsimp
  rw [Nat.pow_add 2 ell 2, Nat.pow_succ]
  have p : 0 < 2^ell := Nat.pow_pos (by decide)
  omega

/-- Sample-space cardinalities. a counts the unshifted union, b the shifted
    union, B the flagged samples, z all samples. W is the witness count. -/
theorem flagBudget {n a b B z W : Nat} (count : 2 * W ≤ 2^n)
    (left : a * 5^n ≤ 2 * W * z) (right : b * 11^n ≤ 2 * W * W * z)
    (union : B ≤ a + b) : 2 * B * 5^n ≤ 3 * z * 2^n := by
  have lhs : a * 5^n ≤ z * 2^n := by
    rw [Nat.mul_comm z]
    exact Nat.le_trans left (Nat.mul_le_mul_right z count)
  have rhs : 2 * b * 5^n ≤ z * 2^n := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^n from Nat.pow_pos (by decide))
    calc
      _ = 2 * b * (5 * 2)^n := by rw [Nat.mul_pow]; ac_rfl
      _ ≤ 2 * b * 11^n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = 2 * (b * 11^n) := Nat.mul_assoc ..
      _ ≤ 2 * (2 * W * W * z) := Nat.mul_le_mul_left 2 right
      _ = z * (2 * W) * (2 * W) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left z count) count
  rw [Nat.mul_assoc 2 B]
  have u := Nat.mul_le_mul_right (5^n) union
  rw [Nat.add_mul] at u
  rw [Nat.mul_assoc 2 b] at rhs
  rw [Nat.mul_assoc 3 z]
  omega

theorem fullBudget {n F z W : Nat} (count : 2 * W ≤ 2^n) (one : W + 1 ≤ 2^n)
    (tails : F * 16^n ≤ (W + 1) * z ∨ F * 16^n ≤ 2 * W * W * z) :
    F * 4^n ≤ z := by
  have h : F * 16^n ≤ 4^n * z := by
    rcases tails with hy | hn
    · exact Nat.le_trans hy (Nat.mul_le_mul_right z
        (Nat.le_trans one (Nat.pow_le_pow_left (by decide) n)))
    · have few : W ≤ 2^n := by omega
      have h := Nat.mul_le_mul count few
      rw [← Nat.mul_pow] at h
      exact Nat.le_trans hn (Nat.mul_le_mul_right z h)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 4^n from Nat.pow_pos (by decide))
  rw [Nat.mul_assoc, ← Nat.mul_pow, Nat.mul_comm z]
  exact h

theorem geometric (n : Nat) : n * 4^n ≤ 2 * 5^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases small : n < 4
    · have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases h with rfl | rfl | rfl | rfl <;> decide
    rw [Nat.pow_succ, Nat.pow_succ]
    calc
      _ = ((n + 1) * 4) * 4^n := by ac_rfl
      _ ≤ (n * 5) * 4^n := Nat.mul_le_mul_right _ (by omega)
      _ = n * 4^n * 5 := by ac_rfl
      _ ≤ 2 * 5^n * 5 := Nat.mul_le_mul_right 5 ih
      _ = _ := Nat.mul_assoc ..

/-- Cost in deterministic verifier calls, conditional on the two tail budgets.
    On B samples pay for every witness on the sample and one witness on all
    coins. On F samples charge all witnesses on all coins in addition. -/
theorem expectedCalls {n B F z W c : Nat} (pos : 0 < n)
    (witnesses : 2 * W ≤ 2^n) (coins : c ≤ 2^n)
    (flags : 2 * B * 5^n ≤ 3 * z * 2^n) (full : F * 4^n ≤ z) :
    B * (W * (144 * n) + c) + F * (W * c) ≤ 220 * z := by
  have brute : F * (W * c) ≤ z := by
    have w : W ≤ 2^n := by omega
    have b := Nat.mul_le_mul w coins
    rw [← Nat.mul_pow] at b
    exact Nat.le_trans (Nat.mul_le_mul_left F b) full
  have cheap : W * (144 * n) + c ≤ 73 * n * 2^n := by
    have h : W * (144 * n) ≤ 72 * n * 2^n := by
      rw [show W * (144 * n) = 72 * n * (2 * W) by rw [show 144 = 72 * 2 from rfl]; ac_rfl]
      exact Nat.mul_le_mul_left _ witnesses
    have e := Nat.le_trans coins (Nat.le_mul_of_pos_left (2^n) pos)
    rw [Nat.mul_assoc 72] at h
    rw [Nat.mul_assoc 73]
    omega
  have scan : B * (W * (144 * n) + c) ≤ 219 * z := by
    refine Nat.le_trans (Nat.mul_le_mul_left B cheap) ?_
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 * 5^n from
      Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
    calc
      _ = (2 * B * 5^n) * (73 * n * 2^n) := by ac_rfl
      _ ≤ 3 * z * 2^n * (73 * n * 2^n) := Nat.mul_le_mul_right _ flags
      _ = 219 * z * (n * 4^n) := by
        rw [show 219 = 3 * 73 from rfl, show 4 = 2 * 2 from rfl, Nat.mul_pow]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (geometric n)
  omega

#print axioms constants
#print axioms noMoment
#print axioms sampleCounts
#print axioms flagBudget
#print axioms fullBudget
#print axioms geometric
#print axioms expectedCalls

end Fallback156
