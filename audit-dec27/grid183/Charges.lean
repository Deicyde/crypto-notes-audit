import Std

namespace Grid183

/-- D = q² - 1. The prefix has one digit beyond floor (2m / D). -/
theorem prefixLength {D m : Nat} (hD : 3 ≤ D) (hm : 0 < m) :
    let d := (2*m) / D + 1
    d ≤ m ∧ 2*m < D*d ∧ D*d ≤ 2*m + D := by
  have lo := Nat.lt_mul_div_succ (2*m) (show 0 < D by omega)
  have hi := Nat.div_mul_le_self (2*m) D
  have small := Nat.mul_le_mul_left (2*m / D) hD
  have eq : D*(2*m/D+1) = (2*m/D)*D + D := by
    rw [Nat.mul_comm D,Nat.succ_mul]
  dsimp only
  omega

/-- If the prefix agrees, a dropped pair is at least m/12 above the
suffix mean. X is the squared distance, D = q² - 1. -/
theorem window {D m d X : Nat} (hd : d ≤ m) (wide : 2*m ≤ D*d)
    (drop : 2*D*m ≤ 12*X + 3*m) : m ≤ 12*X - 2*D*(m-d) := by
  have decomp : 2*D*m = 2*D*(m-d) + 2*(D*d) := by
    rw [← Nat.mul_assoc, ← Nat.mul_add, Nat.sub_add_cancel hd]
  omega

/-- Chebyshev's counting step for positive deviations scaled by 12. -/
theorem tail (xs : List Nat) (m : Nat) :
    (xs.filter (fun x => decide (m ≤ x))).length * m^2 ≤ (xs.map (· ^ 2)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases h : m ≤ x
    · have := Nat.pow_le_pow_left h 2
      simp only [List.filter_cons, decide_eq_true h, ↓reduceIte, List.length_cons,
        Nat.succ_mul, List.map_cons, List.sum_cons]
      omega
    · simp [h]
      omega

/-- N points selected from Q ≤ qN points, P prefixes. 'pairs' is
Cauchy–Schwarz on the P occupancies. The second-moment bound applies to
all full-grid pairs that agree on the prefix. -/
theorem retained {q m N Q P kept bad : Nat}
    (pos : 0 < m) (large : 288*q^6 ≤ m) (dense : Q ≤ q*N)
    (pairs : N^2 ≤ P*(kept + bad))
    (moment : P*bad*m^2 ≤ 144*q^4*m*Q^2) : N^2 ≤ 2*P*kept := by
  have rare : m*(2*P*bad) ≤ m*N^2 := by
    apply Nat.le_of_mul_le_mul_left _ pos
    have a := Nat.mul_le_mul_left (288*q^4*m) (Nat.pow_le_pow_left dense 2)
    have b := Nat.mul_le_mul_right (m*N^2) large
    grind
  have := Nat.le_of_mul_le_mul_left rare pos
  grind

/-- The exact integer count used in Model.Multiplies.product, after
x, y, z have each been increased by one and s is the shortest. -/
def blocks (s y z : Nat) := (s/s+1) * ((y/s+1)*(z/s+1))

theorem rounded {s y z : Nat} (pos : 0 < s) (sy : s ≤ y) (sz : s ≤ z) :
    y*z ≤ blocks s y z * s^2 ∧ blocks s y z * s^2 ≤ 8*y*z := by
  have side {a : Nat} (fits : s ≤ a) : a ≤ (a/s+1)*s ∧ (a/s+1)*s ≤ 2*a := by
    have lo := Nat.lt_mul_div_succ a pos
    rw [Nat.mul_comm s] at lo
    have hi := Nat.div_mul_le_self a s
    rw [Nat.succ_mul] at *
    omega
  have lo := Nat.mul_le_mul (side sy).1 (side sz).1
  have hi := Nat.mul_le_mul (side sy).2 (side sz).2
  unfold blocks
  rw [Nat.div_self pos]
  grind

open Std Lean.Grind
variable {A : Type} [CommRing A] [LE A] [LT A] [IsLinearOrder A]
  [LawfulOrderLT A] [OrderedRing A]

/-- Substitute l = ln q and its upper bound 3 + q/16.
This clears the denominators of 2/(q²-1) < 1/(2q ln q). -/
theorem rates {q l : A} (side : 17 ≤ q) (log : 16*l ≤ 48 + q) :
    4*q*l < q^2 - 1 := by
  have h := OrderedRing.mul_le_mul_of_nonneg_left log (show 0 ≤ q by grind)
  have h' := OrderedRing.mul_le_mul_of_nonneg_left side (show 0 ≤ q by grind)
  grind

/-- For a square price exponent 2+t, compare the batch, Q and kept
exponents, allowing arbitrary K and the grouped case. -/
theorem dominates {t δ ρ σ K j r : A} (tj : 0 < j)
    (pos : 0 < t) (range : δ < t) (one : δ < 1)
    (r0 : 0 < ρ) (r1 : ρ < 1) (gap : ρ < σ) :
    let base := K*(2+t)
    j*(base - (t-δ+σ)) + r < j*(base-ρ*t)+r ∧
    j*(base - t) + r < j*(base-ρ*t)+r := by
  have h := OrderedRing.mul_le_mul_of_nonneg_right
    (show 0 ≤ t-δ by grind) (show 0 ≤ 1-ρ by grind)
  have i := OrderedRing.mul_le_mul_of_nonneg_right (show δ ≤ 1 by grind) (show 0 ≤ ρ by grind)
  have a := OrderedRing.mul_lt_mul_of_pos_right r1 pos
  dsimp only
  constructor
  · have := OrderedRing.mul_lt_mul_of_pos_left (show ρ*t < t-δ+σ by grind) tj
    grind
  · have := OrderedRing.mul_lt_mul_of_pos_left a tj
    grind

#print axioms prefixLength
#print axioms window
#print axioms tail
#print axioms retained
#print axioms rounded
#print axioms rates
#print axioms dominates
end Grid183
