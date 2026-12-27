import Std

namespace Rotation188

theorem nonnegPower (x : Rat) (ok : 0 ≤ x) (n : Nat) : 0 ≤ x^n := by
  induction n with
  | zero => simp; grind
  | succ n ih => rw [Rat.pow_succ]; exact Rat.mul_nonneg ih ok

/-- Elementary replacement for an exponential tail bound. -/
theorem independentMiss (p : Rat) (lo : 0 ≤ p) (hi : p ≤ 1) (r : Nat) :
    (1 + (r : Rat) * p) * (1 - p)^r ≤ 1 := by
  induction r with
  | zero => simp; grind
  | succ r ih =>
    have rr : 0 ≤ (r : Rat) := by grind
    have pos := nonnegPower (1-p) (by grind) r
    have one := Rat.mul_nonneg (Rat.mul_nonneg rr lo) lo
    have two := Rat.mul_nonneg lo lo
    have rest := Rat.mul_nonneg (show 0 ≤ (r:Rat)*p*p+p*p by grind) pos
    rw [Rat.pow_succ]
    grind

theorem boost (p : Rat) (lo : 0 ≤ p) (hi : p ≤ 1) (r : Nat)
    (many : 100 ≤ (r : Rat) * p) : 101 * (1-p)^r ≤ 1 := by
  have pos := nonnegPower (1-p) (by grind) r
  have bigger := Rat.mul_le_mul_of_nonneg_right many pos
  have upper := independentMiss p lo hi r
  grind

/-- A uniform bound on the required squared strength. -/
theorem budget (p excess train hold : Rat) (r : Nat)
    (few : (r : Rat)*p ≤ 101) (ep : 0 ≤ excess)
    (signal : train^2 ≤ p*excess) (extra : hold^2 ≤ excess) :
    (r : Rat)*train^2 + hold^2 ≤ 102*excess := by
  have rr : 0 ≤ (r : Rat) := by grind
  have s := Rat.mul_le_mul_of_nonneg_left signal rr
  have a := Rat.mul_le_mul_of_nonneg_right few ep
  grind

/-- Small growth in every step bounds every power column. -/
theorem slow (a : Nat → Rat) (R : Rat) (positive : 0 ≤ R) (start : a 0 = 1)
    (d : Nat) (small : ∀ j, j < d → a (j+1) ≤ R*a j) :
    a d ≤ R^d := by
  induction d with
  | zero => simp [start]
  | succ d ih =>
    have last := small d (by omega)
    have prev := Rat.mul_le_mul_of_nonneg_left
      (ih fun j lt => small j (by omega)) positive
    rw [Rat.pow_succ]
    grind

/-- A large power column forces a large growth ratio at a nonzero step.
    A linear map cannot leave zero, so a zero column need not be tested. -/
theorem largeStep (a : Nat → Rat) (R : Rat) (positive : 0 ≤ R)
    (start : a 0 = 1) (nonneg : ∀ j, 0 ≤ a j) (zero : ∀ j, a j = 0 → a (j+1) = 0)
    (d : Nat) (large : R^d < a d) :
    ∃ j, j < d ∧ 0 < a j ∧ R*a j < a (j+1) := by
  apply Classical.byContradiction
  intro no
  have upper := slow a R positive start d (by
    intro j hj
    have h := nonneg j
    by_cases e : a j = 0
    · rw [zero j e, e]
      grind
    · have stop : ¬ R*a j < a (j+1) := fun lt => no ⟨j, hj, by grind, lt⟩
      grind)
  grind

/-- 'err' bounds the effect of all noise on the chosen step.
    The two triangle inequalities force the 9/10 cosine test. -/
theorem select (err signal winner proj : Rat)
    (positive : 0 < err) (selected : 21*err ≤ winner)
    (triangle : winner ≤ signal + err) (aligned : signal ≤ proj + err) :
    0 < winner ∧ 9*winner ≤ 10*proj := by grind

/-- The held-out power and the signal can both be accommodated precisely
    in the asserted range of exponents. All expressions are multiplied
    by four to avoid division. -/
theorem room (P b : Rat) (order : 3 ≤ P) (small : 4*b < 1) :
    2 + 4*(P-2)*b < P := by
  have h := Rat.mul_lt_mul_of_pos_right small (show 0 < P-2 by grind)
  grind

theorem success (miss noise digits fail : Rat)
    (a : 101*miss ≤ 1) (b : 100*noise ≤ 1) (c : 100*digits ≤ 1)
    (bound : fail ≤ miss + noise + digits) : 19 < 20*(1-fail) := by grind

/-- Equality of a retained digit at high and low precision. It holds
    even if one or both integer parts overflow the designated slots. -/
theorem crop (w d j a : Nat) (bound : j < 2*w) :
    (a % 2^(2*(w+d))).testBit (j+d) =
      ((a / 2^d) % 2^(2*w)).testBit j := by
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow]
  simp [bound, show j+d < 2*(w+d) by omega]

/-- Staying off all digit boundaries is sufficient to simulate a
    fixed-point observation. x and y are measured in grid units. -/
theorem binStable (x y eps k : Rat)
    (inside : k+eps < x ∧ x < k+1-eps)
    (approx : x-eps ≤ y ∧ y ≤ x+eps) :
    k < y ∧ y < k+1 := by grind

/-- With cosine j*n^(-1/4) and validation strength n^(P/4)/sqrt(j),
    the squared signal in units of n is j^(2(P-2))/j, at least j. -/
theorem endpoint (j P : Nat) (pos : 1 ≤ j) (order : 3 ≤ P) :
    j*j ≤ j^(2*(P-2)) := by
  rw [show j*j = j^2 by grind]
  exact Nat.pow_le_pow_right pos (by omega)

/-- Clear the square root in the power-column estimate. -/
theorem powerGap (n d : Nat) (positive : 1 < n) (steps : n ≤ 2^d) :
    n < 2^d * 2^d := by
  have small := Nat.mul_lt_mul_of_pos_left positive (show 0 < n by omega)
  rw [Nat.mul_one] at small
  exact Nat.lt_of_lt_of_le small (Nat.mul_le_mul steps steps)

#print axioms endpoint
#print axioms powerGap
#print axioms nonnegPower
#print axioms independentMiss
#print axioms boost
#print axioms budget
#print axioms slow
#print axioms largeStep
#print axioms select
#print axioms room
#print axioms success
#print axioms crop
#print axioms binStable
end Rotation188
