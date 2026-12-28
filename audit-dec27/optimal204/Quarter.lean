import Gap

namespace Opt204

def quad (x : Rat) := 2 + 2*x + x*x

theorem majorant {p : Rat} (l : 0 ≤ p) (r : p ≤ 1) (m : Nat) :
    quad (m*p) * (1-p)^m ≤ 2 := by
  induction m with
  | zero => rw [Rat.pow_zero,Rat.mul_one]; unfold quad; grind
  | succ m ih =>
    have up := Rat.mul_nonneg (Rat.natCast_nonneg (a:=m)) l
    have a := Rat.mul_nonneg l l
    have b := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ m*p+p by grind) (show 0 ≤ m*p+p by grind)) l
    have step : quad ((↑m+1)*p)*(1-p) ≤ quad (m*p) := by unfold quad; grind
    have prodStep := Rat.mul_le_mul_of_nonneg_right step
      (Rat.pow_nonneg (n:=m) (show 0 ≤ 1-p by grind))
    rw [next,Rat.pow_succ]
    grind

theorem threshold {p : Rat} (m : Nat) (l : 0 ≤ p) (r : p ≤ 1)
    (enough : 297 ≤ 1000*m*p) : 1 ≤ 4*(1-(1-p)^m) := by
  have mp := Rat.mul_nonneg (Rat.natCast_nonneg (a:=m)) l
  have sq := Rat.mul_le_mul_of_nonneg_right enough mp
  have large : (8 : Rat) ≤ 3*quad (m*p) := by unfold quad; grind
  have h := Rat.mul_le_mul_of_nonneg_right large
    (Rat.pow_nonneg (n:=m) (show 0 ≤ 1-p by grind))
  have val := majorant l r m
  grind

/- B = 2^K, m=floor(B/d), p the probability of one violation.
   Density is the one-draw consequence of CountsErrors at distance ≥ d/3. -/
theorem quarter {B d p : Rat} (m : Nat) (pos : 0 < B)
    (l : 0 ≤ p) (r : p ≤ 1) (many : 99*B ≤ 100*m*d) (density : 3*d ≤ 10*B*p) :
    1 ≤ 4*(1-(1-p)^m) := by
  apply threshold m l r
  have h := Rat.mul_le_mul_of_nonneg_left density (Rat.natCast_nonneg (a:=m))
  apply Rat.le_of_mul_le_mul_right _ pos
  grind

#print axioms majorant
#print axioms threshold
#print axioms quarter
end Opt204
