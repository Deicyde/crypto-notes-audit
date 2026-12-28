import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Rat.Cast.Order

namespace CrossCounts

/-- Restricting the allowed support of a uniform sum-one vector to three
    coordinates makes fixing all three to zero impossible. -/
def three (t : ℚ) := (1-t)^3 + t^3

/-- Probability of zero after averaging the remaining block. -/
def single (t : ℚ) :=
  t+(1-t)*(1-3*(1-t)^2+3*(1-t)^4-three t*(1-t)^3)
def same (t : ℚ) :=
  t+(1-t)*(1-3*(1-t)^2+3*(1-t)^4-three t^2)
def different (t : ℚ) :=
  t+(1-t)*(1-2*(1-t)^2+(1-t)^4)

def paper (t : ℚ) :=
  3*t*single t-t^2*(same t+2*different t)+t^3*different t

/-- The equal nonzero products give (q/2-1)*(t*(1-t)^2)^2,
    written without divisions by the reciprocal field size. -/
def formal (t : ℚ) :=
  let z := 1-(1-t)^3
  t*(z^2+(t/2-t^2)*(1-t)^4)+(1-t)*(1-(1-t)^2)*(2*t*z-t^2)

def factor (t : ℚ) := 5-33*t+71*t^2-65*t^3+22*t^4+2*t^5

theorem diff (t : ℚ) :
    (1-t)*(paper t-formal t)/4096 = t^2*(1-t)^2*factor t/8192 := by
  unfold paper formal single same different three factor
  ring

theorem size (t : ℚ) (pos : 0 < t) (small : t ≤ 1/64) :
    4 < factor t ∧ factor t < 6 := by
  have a := mul_le_mul_of_nonneg_left small pos.le
  have b := mul_le_mul_of_nonneg_left small (sq_nonneg t)
  have c : 0 ≤ t^3 := pow_nonneg pos.le _
  have d := mul_le_mul_of_nonneg_left small c
  have e : 0 ≤ t^4 := pow_nonneg pos.le _
  have f := mul_le_mul_of_nonneg_left small e
  have g : 0 ≤ t^5 := pow_nonneg pos.le _
  unfold factor
  constructor <;> linarith [sq_nonneg t]

theorem costShift (h j old new g : ℚ) (rows : new-old = (5609/2)*h)
    (count : 1 ≤ j*h) :
    2804 < j*(new+g/8) - j*(old+g/8) := by
  linarith [congrArg (fun x => j*x) rows]

#print axioms diff
#print axioms size
#print axioms costShift
end CrossCounts
