import Sharp
namespace Opt204

theorem splitPow (a : Rat) (u v : Nat) : a^(u+v) = a^u * a^v := by
  induction v with
  | zero => rw [Nat.add_zero,Rat.pow_zero,Rat.mul_one]
  | succ v ih => rw [Nat.add_succ,Rat.pow_succ,ih,Rat.pow_succ,Rat.mul_assoc]

theorem groupPow (a : Rat) (h t : Nat) : a^(h*(t+t)) = (a^t * a^t)^h := by
  induction h with
  | zero => simp
  | succ h ih => rw [Nat.succ_mul,splitPow,ih,splitPow a t t,Rat.pow_succ]

theorem gain {a b z : Rat} (l : 0 ≤ a) (r : a ≤ 1) (nz : 0 ≤ z) (gap : 8*a + z ≤ 8*b)
    (n : Nat) : 8*a^n + n*z*a^n ≤ 8*b^n := by
  induction n with
  | zero => simp; grind
  | succ n ih =>
    have p := Rat.pow_nonneg (a:=a) (n:=n) l
    have g := Rat.mul_le_mul_of_nonneg_left gap p
    have u := Rat.mul_le_mul_of_nonneg_right ih (show 0 ≤ b by grind)
    have v := Rat.mul_le_mul_of_nonneg_left (show a ≤ b by grind)
      (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a:=n)) nz) p)
    have w := Rat.mul_le_mul_of_nonneg_left r (Rat.mul_nonneg p nz)
    rw [Rat.pow_succ,Rat.pow_succ,next]
    grind

/- q=1/d, x=h/B, m=floor(B/d), t=ceil(B/(2dh)).
   These premises leave a quantitative gap when B ≥ 16hd². -/
theorem iid_gap {q x : Rat} (h m t : Nat) (l : 0 ≤ q) (r : q ≤ 1)
    (small : 2*h*q ≤ 1) (xl : 0 ≤ x) (xr : x ≤ 1) (count : m ≤ h*(t+t))
    (lo : q ≤ 2*t*x) (hi : 16*t*x ≤ 8*q+q*q) :
    16*(1-(1-x)^m) + h*q*q ≤ 16*(1-(1-q)^h) := by
  have qq := Rat.mul_nonneg l l
  have q1 := Rat.mul_le_mul_of_nonneg_left r l
  have tx := Rat.mul_nonneg (Rat.natCast_nonneg (a:=t)) xl
  have tx1 : t*x ≤ 1 := by grind
  have a := Rat.mul_le_mul_of_nonneg_left lo l
  have b := Rat.mul_le_mul_of_nonneg_right lo tx
  have c := bern xl xr t
  have v := Rat.mul_le_mul_of_nonneg_left c (show 0 ≤ 1-t*x by grind)
  have w := Rat.mul_le_mul_of_nonneg_right c (Rat.pow_nonneg (n:=t) (show 0 ≤ 1-x by grind))
  have block : 8*(1-q)+q*q ≤ 8*((1-x)^t * (1-x)^t) := by grind
  have g := gain (by grind) (by grind) qq block h
  have br := bern l r h
  have halved : (1 : Rat) ≤ 2*(1-q)^h := by grind
  have factor := Rat.mul_le_mul_of_nonneg_left halved
    (Rat.mul_nonneg (Rat.natCast_nonneg (a:=h)) qq)
  have bound := decay (a:=1-x) (by grind) (by grind) _ _ count
  rw [groupPow] at bound
  grind

#print axioms splitPow
#print axioms groupPow
#print axioms gain
#print axioms iid_gap
end Opt204
