import Std

/- Arithmetic and finite checks only. This file does not formalize the
   Hilbert space argument, the sample construction or the entropy theorem. -/
namespace HiddenCoin

-- Multiply all weights by d^t, with t = u + 1. Same basis and equal labels
-- contribute 2d * d^t, different bases contribute 2d^2.
theorem normalize (d u : Nat) :
    2*d*d^(u+1) + 2*d*d = 2*d*d*(d^u+1) := by
  rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one]
  ac_rfl

-- The orthogonal complement of the equal-basis supports has dimension
-- (d-1)^2. Substitute d = a+1 to avoid truncated subtraction.
theorem complement (a : Nat) :
    1 + 2*a + a^2 = (a+1)^2 := by
  rw [Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add]
  simp only [Nat.one_mul, Nat.mul_one, Nat.two_mul]
  ac_rfl

-- At least 1/4 of the maximally mixed component lies outside, d ≥ 2.
theorem quarter (a : Nat) (ha : 1 ≤ a) :
    (a+1)^2 ≤ 4 * a^2 := by
  have h : a+1 ≤ 2*a := by omega
  have h' := Nat.mul_le_mul h h
  rw [Nat.pow_two, Nat.pow_two]
  exact Nat.le_trans h' (Nat.le_of_eq (by rw [show 4 = 2*2 from rfl]; ac_rfl))

-- For d=2, the equal-label vectors |00>, |11>, |++>, |--> are
-- represented without normalization. The antisymmetric vector is perpendicular
-- to all four, and its overlap with |0+> is nonzero.
def inner (v w : Int × Int × Int × Int) : Int :=
  v.1*w.1 + v.2.1*w.2.1 + v.2.2.1*w.2.2.1 + v.2.2.2*w.2.2.2
def singlet : Int × Int × Int × Int := (0,1,-1,0)
theorem detector :
    inner singlet (1,0,0,0) = 0 ∧ inner singlet (0,0,0,1) = 0 ∧
    inner singlet (1,1,1,1) = 0 ∧ inner singlet (1,-1,-1,1) = 0 ∧
    inner singlet (1,1,0,0) = 1 := by decide

-- (11/12)^100 < 1/6000.
theorem hundred : 6000 * (11:Nat)^100 < 12^100 := by decide

-- Error bookkeeping for Losses.md after clearing denominators.
theorem losses (l : Nat) :
    22*(l+20) + 2*(3*(2*l+48)+3*(2*l+40)) + 3*((l+24)+l)
      = 52*(l+20) := by omega

theorem penalty : 2 * (52*(300+20) + 25) = (1111:Nat)*30 := by decide

#print axioms normalize
#print axioms complement
#print axioms quarter
#print axioms detector
#print axioms hundred
#print axioms losses
#print axioms penalty
end HiddenCoin
