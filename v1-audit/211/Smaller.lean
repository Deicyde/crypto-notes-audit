import Std

namespace SmallerGrid

/-- Cleared form of Bernoulli's inequality at C/(C+δ). -/
theorem bernoulli (C δ d : Nat) :
    (C+δ)*(C+δ)^d ≤ (C+δ)*C^d + d*δ*(C+δ)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := Nat.mul_le_mul_right C ih
    have j := Nat.mul_le_mul_left (d*δ)
      (Nat.mul_le_mul_left ((C+δ)^d) (Nat.le_add_right C δ))
    rw [Nat.pow_succ, Nat.pow_succ]
    grind

private theorem clear (B C δ d : Nat) (hc : C + 2*δ = B)
    (h : 2*(d+1)*δ ≤ B) :
    B*(C+δ) + (B+2*d*δ)*(d*δ) ≤ (B+2*d*δ)*(C+δ) := by
  subst B
  have h' := Nat.mul_le_mul_left (d*δ) h
  grind

/-- At the smaller cutoff the relative excess is at most 2dδ/B.
    The hypothesis of Lemma 5.2 bounds this by η/2. -/
theorem half (B δ d : Nat) (hd : 0 < d) (hb : 0 < B) (h : 4*d*δ ≤ B) :
    let C := B - 2*δ
    B * (C+δ)^d ≤ (B+2*d*δ) * C^d := by
  let C := B - 2*δ
  have h' : 2*(d+1)*δ ≤ B := Nat.le_trans (Nat.mul_le_mul_right δ (by omega)) h
  have h'' : 2*δ ≤ B := Nat.le_trans (Nat.mul_le_mul_right δ (by omega)) h'
  have hc : C + 2*δ = B := Nat.sub_add_cancel h''
  have hp : 0 < C+δ := by omega
  have a := Nat.mul_le_mul_right ((C+δ)^d) (clear B C δ d hc h')
  have b := Nat.mul_le_mul_left (B+2*d*δ) (bernoulli C δ d)
  change B * (C+δ)^d ≤ (B+2*d*δ) * C^d
  apply Nat.le_of_mul_le_mul_left _ hp
  grind

theorem tight : 4 * (2 + 1)^1 = (4 + 2*1*1) * 2^1 := by decide

#print axioms bernoulli
#print axioms half
#print axioms tight
end SmallerGrid
