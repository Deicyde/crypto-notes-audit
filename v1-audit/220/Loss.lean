import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Changes of Zhang--Yeung under one local channel and the two measurements.
   Real variables below are entropy or information values, in bits. -/
namespace Audit220
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def zy (a c d ab ac ad bc bd cd acd bcd : R) : R :=
  -a - 2*c - 2*d - ab + 3*ac + 3*ad + bc + bd + 3*cd - 4*acd - bcd

theorem symmetric (a c d ab ac ad bc bd cd acd bcd : R) :
    zy a c d ab ac ad bc bd cd acd bcd =
    zy a d c ab ad ac bd bc cd acd bcd := by
  unfold zy
  ring

/-- s is the change in the single entropy, x a change in a pair
or triple entropy. x-s is the drop in the corresponding mutual information. -/
theorem channel (a c d ab ac ad bc bd cd acd bcd s x y z u v : R)
    (xa : x ≤ u) (yb : y ≤ v) (zd : z ≤ u) :
    zy a (c+s) d ab (ac+x) ad (bc+y) bd (cd+z) (acd+u) (bcd+v) -
      zy a c d ab ac ad bc bd cd acd bcd ≤ 2*(z-s) := by
  unfold zy
  linarith

def info (x y xy : R) := x+y-xy

/-- The channel loss equals S(C) minus the measurement's information
about the purifying system. The two average post-measurement entropies
agree because each conditional vector on the other systems is pure. -/
theorem purification (c d e z f joint : R) (pure : joint = e) :
    info c d joint - info z d (z+f) = c - info z e (z+f) := by
  unfold info
  rw [pure]
  ring

theorem spare (c d e z f joint m : R) (pure : joint = e)
    (keep : m ≤ info z e (z+f)) :
    info c d joint - info z d (z+f) ≤ c - m := by
  rw [purification c d e z f joint pure]
  linarith

theorem combine (x y z a b c s t : R)
    (first : y-x ≤ 2*(a-b)) (second : z-y ≤ 2*(b-c))
    (classical : 0 ≤ z) (left : a-b ≤ s) (right : b-c ≤ t) :
    0 ≤ x + 2*(s+t) := by linarith

theorem sharp :
    zy (1:ℚ) 0 1 1 1 1 1 1 1 1 1 -
    zy (1:ℚ) 1 1 1 1 1 1 1 1 1 1 = 2 := by
  unfold zy
  ring

/-- For a joint measurement on many originals, pair each basis
string with its complement. The two observed entropies add to at least m. -/
theorem uncertainty (m left right state : R)
    (pos : 0 ≤ state) (data : m-right ≤ left-state) :
    m ≤ left+right := by linarith

theorem obstruction (m n initial after penalty : R)
    (large : 2 * 17200001 < m) (pos : 0 < n)
    (input : n*(m-1) ≤ initial) (cap : 2*after ≤ n*m)
    (total : penalty ≤ n*172) :
    100000*penalty < initial-after := by
  have big := mul_lt_mul_of_pos_left large pos
  linarith

#print axioms symmetric
#print axioms channel
#print axioms purification
#print axioms spare
#print axioms combine
#print axioms sharp
#print axioms uncertainty
#print axioms obstruction
end Audit220
