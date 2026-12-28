import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.Tactic.Ring

/- Determinant and power calculations for the two comparisons of congruence covers.
   All polynomials are in the indeterminate X. -/
namespace BallRadius
open Polynomial

variable {F : Type} [Field F]

/-- For determinant one, a congruence modulo X^m forces twice the precision on the trace.
    The degree hypothesis comes from a cyclically reduced alternating product. -/
theorem trace_bound {a b c d : F[X]} {m r : ℕ}
    (det : a*d - b*c = 1)
    (ha : X^m ∣ a-1) (hb : X^m ∣ b) (hc : X^m ∣ c) (hd : X^m ∣ d-1)
    (deg : (a+d-2).natDegree ≤ r) (small : r < 2*m) : a+d = 2 := by
  have div : X^(2*m) ∣ (a+d-2) := by
    rw [two_mul, pow_add, show a+d-2 = b*c - (a-1)*(d-1) by
      calc
        a+d-2 = b*c - (a-1)*(d-1) + (a*d-b*c-1) := by ring
        _ = _ := by rw [det, sub_self, add_zero]]
    exact dvd_sub (mul_dvd_mul hb hc) (mul_dvd_mul ha hd)
  apply sub_eq_zero.mp
  by_contra ne
  have bound := natDegree_le_of_dvd div ne
  rw [natDegree_X_pow] at bound
  exact small.not_ge (bound.trans deg)

/-- The top coefficient does not cancel in the trace of a cyclic word. -/
theorem cyclic_length {a b c d : F[X]} {m ℓ : ℕ}
    (det : a*d - b*c = 1)
    (ha : X^m ∣ a-1) (hb : X^m ∣ b) (hc : X^m ∣ c) (hd : X^m ∣ d-1)
    (deg : (a+d-2).natDegree = ℓ) (pos : 0 < ℓ) : 2*m ≤ ℓ := by
  by_contra! h
  have tr := trace_bound det ha hb hc hd deg.le h
  rw [tr, sub_self, natDegree_zero] at deg
  exact pos.ne deg

/-- Multiply on the right by T(x) with rows [xX,1] and [1,0].
    T(x) T(y) is the horizontal step with coefficient x followed by
    the vertical step with coefficient y. -/
inductive Word : ℕ → F[X] → F[X] → F[X] → F[X] → Prop where
  | first {x : F} (hx : x ≠ 0) : Word 1 (C x * X) 1 1 0
  | step {n : ℕ} {a b c d : F[X]} {x : F} (w : Word n a b c d) (hx : x ≠ 0) :
      Word (n+1) (a * C x * X + b) a (c * C x * X + d) c

theorem degrees {a b c d : F[X]} {n : ℕ} (w : Word n a b c d) :
    a.natDegree = n ∧ b.natDegree < n ∧ c.natDegree < n ∧ d.natDegree < n ∧
    a*d-b*c = (-1)^n := by
  induction w with
  | first hx => simp [natDegree_C_mul hx]
  | @step n a b c d x w hx ih =>
    obtain ⟨ha,hb,hc,hd,det⟩ := ih
    have ne : a ≠ 0 := by
      rintro rfl
      rw [natDegree_zero] at ha
      omega
    have high : (a*C x*X).natDegree = n+1 := by
      rw [natDegree_mul_X (mul_ne_zero ne (C_ne_zero.mpr hx)), natDegree_mul_C hx, ha]
    have low : (c*C x*X).natDegree ≤ n := by
      apply (natDegree_mul_le ..).trans
      rw [natDegree_mul_C hx, natDegree_X]
      omega
    refine ⟨(natDegree_add_eq_left_of_natDegree_lt (hb.trans (by omega))).trans high,
      by omega, Nat.lt_succ_of_le (natDegree_add_le_of_degree_le low hd.le), by omega, ?_⟩
    rw [pow_succ, ← det]
    ring

/-- Every nonempty even alternating product equal to the identity modulo X^m
    has at least 2m letters. Start the cyclic word with a horizontal letter. -/
theorem no_short_word {a b c d : F[X]} {m n : ℕ} (w : Word n a b c d) (even : Even n)
    (ha : X^m ∣ a-1) (hb : X^m ∣ b) (hc : X^m ∣ c) (hd : X^m ∣ d-1) : 2*m ≤ n := by
  obtain ⟨h,_,_,lt,det⟩ := degrees w
  have pos : 0 < n := (Nat.zero_le _).trans_lt lt
  have one : (-1 : F[X])^n = 1 := by
    obtain ⟨k,hk⟩ := even
    rw [hk, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have top : (a+d).natDegree = n :=
    (natDegree_add_eq_left_of_natDegree_lt (h.symm ▸ lt : d.natDegree < a.natDegree)).trans h
  refine cyclic_length (det.trans one) ha hb hc hd ?_ pos
  rw [natDegree_sub_eq_left_of_natDegree_lt, top]
  rw [top, natDegree_ofNat]
  exact pos

#print axioms degrees
#print axioms no_short_word

/-- The horizontal and vertical steps of size one give I + (X : F[X]) • W, where W at zero swaps
    the coordinates. The following calculation retains the first nonzero term. -/
theorem first_term (p n : ℕ) [Fact p.Prime] [CharP F p]
    (W : Matrix (Fin 2) (Fin 2) F[X]) (i j : Fin 2)
    (unit : ((W.map (constantCoeff : F[X] →+* F))^(p^n)) i j ≠ 0) :
    let P := (1 + (X : F[X]) • W)^(p^n) - 1
    (∀ a b, X^(p^n) ∣ P a b) ∧ ¬ X^(p^n+1) ∣ P i j := by
  have pow : (1 + (X : F[X]) • W)^(p^n) - 1 = (X : F[X])^(p^n) • (W^(p^n)) := by
    rw [add_pow_char_pow_of_commute p n (Commute.one_left _), one_pow, add_sub_cancel_left, smul_pow]
  dsimp only
  rw [pow]
  constructor
  · intro a b
    rw [Matrix.smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _
  · rw [Matrix.smul_apply, smul_eq_mul, pow_succ]
    intro h
    have hx := (mul_dvd_mul_iff_left (pow_ne_zero (p^n) (X_ne_zero (R := F)))).mp h
    obtain ⟨f,hf⟩ := hx
    apply unit
    rw [← Matrix.map_pow, Matrix.map_apply, hf, map_mul]
    change (X : F[X]).coeff 0 * _ = 0
    rw [coeff_X_zero, zero_mul]

/-- In the binary example one can always take the upper left entry.
    This particular matrix I + X • W is the product of two unit steps. -/
theorem unit_steps (n : ℕ) [CharP F 2] :
    let W : Matrix (Fin 2) (Fin 2) F[X] := !![X, 1; 1, 0]
    let m := 2^(n+1)
    let P := (1 + (X : F[X]) • W)^m - 1
    (∀ a b, X^m ∣ P a b) ∧ ¬ X^(m+1) ∣ P 0 0 := by
  dsimp only
  apply first_term
  have swap : (!![X, 1; 1, 0] : Matrix (Fin 2) (Fin 2) F[X]).map
      (constantCoeff : F[X] →+* F) = !![0, 1; 1, 0] := by
    have zero : constantCoeff (X : F[X]) = 0 := coeff_X_zero
    ext i j
    fin_cases i <;> fin_cases j <;> simp [zero]
  have inv : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) F)^2 = 1 := by
    rw [sq, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [swap, pow_succ', pow_mul, inv, one_pow]
  simp

#print axioms unit_steps
#print axioms trace_bound
#print axioms cyclic_length
#print axioms first_term
end BallRadius
