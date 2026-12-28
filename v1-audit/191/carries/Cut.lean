/-! Read the forward digits and the affine suffix at the same cut. -/
namespace MatrixMortality.SL3.Cut

variable (ε : ℕ → Bool) (x : ℕ → ℕ) (α β : ℕ → ℤ) (r s : ℤ)

/-- The carry at zero is zero. At one it pays for the target's second coordinate.
At each later index use the previous two carries and equation (7.2). -/
def pair : ℕ → ℤ × ℤ
  | 0 => (0, s - β 1 * x 1)
  | k + 1 =>
    let v := pair k
    (v.2, v.1 - quotient ε x (k+1) * v.2 -
        (β k * x k + α (k+1) * x (k+1) + β (k+2) * x (k+2) - if k = 0 then r else 0))

/-- The formula holds even for a missed target. No condition on the far endpoint is imposed. -/
theorem residual (origin : β 0 = 0) (k : ℕ) (P Q : ℤ) :
    blocks ε x α β k • vec (k+1).bodd P Q - ![r, s] =
      (P + β k * x k - (pair ε x α β r s k).1 - (if k = 0 then r else 0)) • ξ ε x (k+1) +
      (Q - β (k+1) * x (k+1) - (pair ε x α β r s k).2) • ξ ε x k := by
  induction k generalizing P Q with
  | zero =>
    rw [blocks, one_smul, origin, pair, ξ, ξ]
    ext i
    fin_cases i <;> simp [vec] <;> ring
  | succ k ih =>
    rw [blocks, mul_smul, Nat.bodd_succ (k+1), vec_not, lambda_pow_smul, ih, ξ, pair]
    simp only [quotient, Nat.succ_ne_zero, if_false]
    module

theorem independent (k : ℕ) (a b : ℤ) :
    a • ξ ε x (k+1) + b • ξ ε x k = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have first := congrFun h 0
    have second := congrFun h 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at first second
    have det := det_ξ (ε := ε) (x := x) k
    have unit : (-1:ℤ)^k ≠ 0 := by simp
    constructor
    · exact (mul_eq_zero_iff_right unit).1 (by
        linear_combination -a * det + ξ ε x k 1 * first - ξ ε x k 0 * second)
    · exact (mul_eq_zero_iff_right unit).1 (by
        linear_combination -b * det - ξ ε x (k+1) 1 * first + ξ ε x (k+1) 0 * second)
  · rintro ⟨rfl, rfl⟩
    simp

theorem agreement (origin : β 0 = 0) (k : ℕ) (P Q : ℤ) :
    blocks ε x α β k • vec (k+1).bodd P Q = ![r, s] ↔
      (pair ε x α β r s k).1 = P + β k * x k - (if k = 0 then r else 0) ∧
      (pair ε x α β r s k).2 = Q - β (k+1) * x (k+1) := by
  rw [← sub_eq_zero, residual ε x α β r s origin, independent]
  omega

theorem endpoints (origin : β 0 = 0) {L : ℕ} (len : 0 < L) (last : β (L+1) = 0) :
    translation (blocks ε x α β L) = ![r, s] ↔
      (pair ε x α β r s L).1 = β L * x L ∧ (pair ε x α β r s L).2 = 0 := by
  simpa only [vec_zero, ← translation_eq_smul_zero, last, zero_mul, zero_add, if_neg (ne_of_gt len), sub_zero]
    using agreement ε x α β r s origin L 0 0

end MatrixMortality.SL3.Cut
