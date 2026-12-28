import Bounds
namespace Opt204

def avoid (N Q : Rat) (i : Nat) : Rat := 1 - Q / (N-i)

theorem unit {N Q : Rat} {h i : Nat} (size : (h:Rat)+Q ≤ N) (pos : 0 ≤ Q) (hi : i < h) :
    0 ≤ avoid N Q i ∧ avoid N Q i ≤ 1 := by
  have strict : (i:Rat) + 1 ≤ h := by
    rw [← next]
    exact Rat.natCast_le_natCast.mpr hi
  have den : 0 < N-i := by grind
  have cancel := Rat.div_mul_cancel (a:=Q) (show N-i ≠ 0 by grind)
  unfold avoid
  constructor <;> apply Rat.le_of_mul_le_mul_right _ den <;> grind

/- A lower bound on the probability of missing h distinct uniform positions.
   The query fraction is at most q and e(N-h) is at least h. -/
theorem upper {N Q q e : Rat} (h : Nat) (size : (h:Rat)+Q ≤ N) (pos : 0 ≤ Q)
    (l : 0 ≤ q) (r : q ≤ 1) (budget : Q ≤ N*q) (ne : 0 ≤ e)
    (slack : (h:Rat) ≤ e*(N-h)) :
    1 - survival (avoid N Q) h ≤ 1 - (1-q)^h + h*e := by
  have low (i : Nat) (hi : i < h) : 1-q-e ≤ avoid N Q i := by
    have v : (i:Rat) + 1 ≤ h := by rw [←next]; exact Rat.natCast_le_natCast.mpr hi
    have den : 0 < N-i := by grind
    have cancel := Rat.div_mul_cancel (a:=Q) (show N-i ≠ 0 by grind)
    have s := Rat.mul_le_mul_of_nonneg_left (show (i:Rat) ≤ h by grind) ne
    have t := Rat.mul_le_mul_of_nonneg_left r (Rat.natCast_nonneg (a:=i))
    unfold avoid
    apply Rat.le_of_mul_le_mul_right _ den
    grind
  have a := approx (show 0 ≤ 1-q by grind) (by grind) ne _ h
    (fun _ hi => unit size pos hi) low
  grind

/- A sample of Q distinct buckets out of N. Given h distinct bad buckets, the miss
   probability is the same as sampling the h bad labels without replacement. -/
theorem subset {N Q q : Rat} (h : Nat) (size : (h:Rat)+Q ≤ N) (pos : 0 ≤ Q)
    (l : 0 ≤ q) (r : q ≤ 1) (budget : N*q ≤ Q) :
    survival (avoid N Q) h ≤ (1-q)^h := by
  apply miss (by grind) _ _ (fun _ hi => unit size pos hi)
  intro i hi
  have v : (i:Rat) + 1 ≤ h := by rw [←next]; exact Rat.natCast_le_natCast.mpr hi
  have den : 0 < N-i := by grind
  have cancel := Rat.div_mul_cancel (a:=Q) (show N-i ≠ 0 by grind)
  have s := Rat.mul_nonneg (Rat.natCast_nonneg (a:=i)) l
  unfold avoid
  apply Rat.le_of_mul_le_mul_right _ den
  grind

theorem constant (q : Rat) (h : Nat) : survival (fun _ => q) h = q^h := by
  induction h with
  | zero => rw [survival,Rat.pow_zero]
  | succ h ih => rw [survival,ih,Rat.pow_succ]

theorem near {N Q q e γ : Rat} (h : Nat) (size : (h:Rat)+Q ≤ N) (pos : 0 ≤ Q)
    (l : 0 ≤ q) (r : q ≤ 1) (budget : N*(q-e) ≤ Q) (ne : 0 ≤ e) (lt : e ≤ q)
    (loss : 0 ≤ γ) :
    1 - (1-q)^h - γ - h*e ≤ (1-γ)*(1-survival (avoid N Q) h) := by
  have a := subset h size pos (by grind) (by grind) budget
  have b := approx (a:=1-(q-e)) (by grind) (by grind) ne (fun _ => 1-q) h
    (by intros; constructor <;> grind) (by intros; grind)
  rw [constant] at b
  have nn := Rat.mul_nonneg loss (prod _ h (fun _ hi => unit size pos hi)).1
  grind

theorem far {p : Rat} (l : 0 ≤ p) (r : p ≤ 1) (m : Nat) (large : 1 ≤ m*p) :
    1 ≤ 2*(1-(1-p)^m) := by
  have aux (k : Nat) : (1+k*p)*(1-p)^k ≤ 1 := by
    induction k with
    | zero => simp; grind
    | succ k ih =>
      have x := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a:=k)) l) l
      have y := Rat.mul_nonneg l l
      have h : (1+((k:Rat)+1)*p)*(1-p) ≤ 1+k*p := by grind
      have z := Rat.mul_le_mul_of_nonneg_right h (Rat.pow_nonneg (n:=k) (show 0 ≤ 1-p by grind))
      rw [next,Rat.pow_succ]
      grind
  have h := Rat.mul_le_mul_of_nonneg_right large (Rat.pow_nonneg (n:=m) (show 0 ≤ 1-p by grind))
  have := aux m
  grind

#print axioms unit
#print axioms upper
#print axioms subset
#print axioms constant
#print axioms near
#print axioms far
end Opt204
