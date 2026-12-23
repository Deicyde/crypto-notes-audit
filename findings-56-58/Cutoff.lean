import Std

/- Independent arithmetic for Note 211, Lemma 5.2. All inequalities use
   natural numbers. No rank, matrix or field theorems are assumed here. -/
namespace Cutoff

def ratio (d : Nat) := d ^ 2 * 2 ^ (d + 5)
def bound (d i : Nat) := 2 * ratio d ^ (d - 1 - i)

private theorem square (d : Nat) : d ^ 2 ≤ 2 ^ (d + 1) := by
  induction d with
  | zero => decide
  | succ d ih =>
    have := Nat.lt_two_pow_self (n := d)
    rw [Nat.pow_succ 2 (d + 1)]
    rw [Nat.pow_succ 2 d] at ih ⊢
    grind

private theorem ratio_le (d : Nat) : ratio d ≤ 4 ^ (d + 3) := by
  unfold ratio
  apply Nat.le_trans (Nat.mul_le_mul_right _ (square d))
  rw [← Nat.pow_add, show 4 = 2 ^ 2 from rfl, ← Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  omega

/-- Everywhere the construction invokes the lemma, the field-size
threshold is at least 64 times the required 2B. -/
theorem slack (d i : Nat) (hd : 0 < d) :
    64 * (2 * bound d i) ≤ 4 ^ ((d+1)^2) := by
  have expo : 4 + (d + 3) * (d-1-i) ≤ (d+1)^2 := by
    cases d with
    | zero => omega
    | succ n =>
      have h := Nat.mul_le_mul_left (n+1+3) (show n+1-1-i ≤ n by omega)
      grind
  unfold bound
  calc
    _ = 4^4 * ratio d ^ (d-1-i) := by omega
    _ ≤ 4^4 * (4^(d+3)) ^ (d-1-i) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (ratio_le d) _)
    _ = 4 ^ (4 + (d + 3) * (d-1-i)) := by rw [Nat.pow_add 4 4, Nat.pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) expo

theorem sharp : 64 * (2 * bound 1 0) = 4 ^ ((1+1)^2) := by decide

/-- The smaller even cutoff C = B - 2δ leaves enough room for the product. -/
theorem room (d B δ Q : Nat) (hd : 0 < d) (hb : 0 < B) (even : 2 ∣ B)
    (field : B ≤ Q) (degree : 4*d*δ ≤ B) :
    let C := B - 2*δ
    0 < C ∧ 2 ∣ C ∧ C ≤ B ∧ B ≤ 2*C ∧ C + δ ≤ Q ∧ 2*d*δ ≤ C := by
  have h := Nat.le_mul_of_pos_left δ hd
  rw [Nat.mul_assoc] at degree
  obtain ⟨m,hm⟩ := even
  dsimp
  refine ⟨by omega, ⟨m - δ, by omega⟩, by omega, by omega, by omega, ?_⟩
  rw [Nat.mul_assoc]
  omega

/-- An integer form of (1+δ/C)^d ≤ 1 + 2dδ/C for 2dδ ≤ C. -/
theorem growth (d C δ : Nat) (small : 2*d*δ ≤ C) :
    C * (C+δ)^d ≤ C^d * (C + 2*d*δ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h : 2*d*δ ≤ C := by grind
    have half := Nat.mul_le_mul_right δ h
    have step : (C + 2*d*δ) * (C+δ) ≤ C * (C + 2*(d+1)*δ) := by grind
    rw [Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_right _ (ih h))
    rw [Nat.mul_assoc (C^d) (C + 2*d*δ), Nat.mul_assoc (C^d) C]
    exact Nat.mul_le_mul_left _ step

#print axioms slack
#print axioms sharp
#print axioms room
#print axioms growth
end Cutoff
