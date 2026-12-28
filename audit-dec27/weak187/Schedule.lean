import Std

namespace Weak187

/-- L is the large dyadic exponent. The branch under consideration
uses a small graph of log-size d=L-b. -/
def gap (L k : Nat) := L/k+1

theorem split_length (L k : Nat) (large : 2 ≤ k) (pos : 1 ≤ L) :
    gap L k ≤ L ∧ L < k*gap L k ∧ k*(gap L k - 1) ≤ L := by
  have m := Nat.mul_div_le L k
  have p := Nat.lt_mul_div_succ L (by omega : 0 < k)
  have s := Nat.mul_le_mul_right (L/k) large
  unfold gap
  rw [Nat.add_sub_cancel]
  exact ⟨by omega,p,m⟩

/-- The clock uses s=floor(sqrt L). For fixed k the witness branch
eventually subtracts more than s bits from L. -/
theorem slack (L k s : Nat) (square : s*s ≤ L) (enough : k ≤ s)
    (pos : 0 < k) : s+1 ≤ gap L k := by
  have h : s*k ≤ L := Nat.le_trans (Nat.mul_le_mul_left s enough) square
  exact Nat.succ_le_succ ((Nat.le_div_iff_mul_le pos).2 h)

/-- For theta=t/u >= 2 the simulated time exponent theta*d + b fits
the integer exponent floor(theta*L)-s. The first inequality also
covers the dense small graph. -/
theorem time (t u L b s : Nat) (pos : 0 < u) (base : 2*u ≤ t)
    (fit : b ≤ L) (buffer : s+1 ≤ b) :
    2*(L-b) ≤ t*L/u-s ∧ t*(L-b)+u*b ≤ u*(t*L/u-s) := by
  have a := Nat.mul_le_mul_right b base
  have c := Nat.mul_le_mul_left u buffer
  have d := Nat.lt_mul_div_succ (t*L) pos
  have e := Nat.mul_le_mul_right (L-b) base
  have eq : t*(L-b)+t*b = t*L := by
    rw [← Nat.mul_add, Nat.sub_add_cancel fit]
  rw [Nat.mul_succ] at c d
  rw [Nat.mul_assoc] at a e
  have bound : t*(L-b)+u*b ≤ u*(t*L/u-s) := by rw [Nat.mul_sub u]; omega
  refine ⟨?_,bound⟩
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_left_comm u 2]
  omega

/-- k=8i. Size and program selection costs at most 2s bits, success at
the small size loses b bits, and lifting the solution loses 3b+7. -/
theorem success (L i b s : Nat) (room : 8*i*(b-1) ≤ L)
    (big : 8 ≤ b) (short : s ≤ b) :
    i*(2*s+b+(3*b+7)) ≤ L := by
  have h : 2*s+b+(3*b+7) ≤ 8*(b-1) := by omega
  rw [Nat.mul_comm 8 i, Nat.mul_assoc] at room
  exact Nat.le_trans (Nat.mul_le_mul_left i h) room

theorem grows (L k : Nat) (large : 2 ≤ k) : L ≤ 2*(L-gap L k)+2 := by
  have h := Nat.mul_le_mul_right (L/k) large
  have h' := Nat.mul_div_le L k
  unfold gap
  omega

/-- The two exact losses before the final rounding to 21 and 45.
Here the second product uses alpha = 14/100. -/
theorem rounding :
    2*321+6*1000 < 21*321 ∧ 2*14+6*100 < 45*14 := by decide

#print axioms split_length
#print axioms slack
#print axioms time
#print axioms success
#print axioms grows
#print axioms rounding
end Weak187
