import Std

/- Note 195. A common same-coordinate shift would give a commuting
   square at the origin. Functions on Bool record the four corners. -/
namespace ShiftCheck

theorem corners {X : Type} (U V : X → X) (F : Bool → Bool → X)
    (row : ∀ y, F true y = U (F false y))
    (col : ∀ x, F x true = V (F x false)) :
    U (V (F false false)) = V (U (F false false)) := by
  rw [← col false, ← row true, col true, row false]

/-- Pair coordinates are the coefficient of z in the lower left entry
    and the coefficient of z² in the upper left. For products generated
    by the two steps the constant term is the identity. -/
def up {K : Type} [Add K] (p : K × K) : K × K := (p.1,p.2+p.1)
def down {K : Type} [Add K] [OfNat K 1] (p : K × K) : K × K := (p.1+1,p.2)

theorem obstruction {K : Type} [Add K] [OfNat K 0] [OfNat K 1]
    (zero_add : ∀ a : K, 0+a = a) (nz : (1 : K) ≠ 0)
    (F : Bool → Bool → K × K) (atZero : F false false = (0,0))
    (row : ∀ y, F true y = up (F false y))
    (col : ∀ x, F x true = down (F x false)) : False := by
  have eq := congrArg Prod.snd (corners up down F row col)
  rw [atZero] at eq
  simp only [up, down, zero_add] at eq
  exact nz eq

/-- Bound for the x-degree of the row representative from its factors. -/
def bound (h : Nat) : Nat → Nat
  | 0 => h
  | k+1 => bound h k + 2*h*(h^2)^k

theorem row_fits (h : Nat) (hh : 4 ≤ h) (k : Nat) :
    bound h (k+1) < (h^2)^(k+1) := by
  have gap : 3*h < h^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have step (i : Nat) (small : bound h i ≤ h*(h^2)^i) :
      bound h (i+1) < (h^2)^(i+1) := by
    have pos : 0 < (h^2)^i := Nat.pow_pos (Nat.pow_pos (by omega))
    have strong := Nat.mul_lt_mul_of_pos_right gap pos
    rw [bound, Nat.pow_succ (h^2) i, Nat.mul_comm ((h^2)^i) (h^2)]
    rw [Nat.mul_assoc] at strong
    rw [Nat.mul_assoc 2]
    omega
  induction k with
  | zero => exact step 0 (by simp [bound])
  | succ k ih =>
    exact step (k+1) (Nat.le_trans (Nat.le_of_lt ih) (Nat.le_mul_of_pos_left _ (by omega)))

theorem sizes : 64*64*17 - 57143 = 12489 ∧
    2*(64*64*17) - 126775 = 12489 ∧
    (17+16+15+14+13+12+11+10)^2 = 11664 ∧
    11664 < 12489 ∧ 12489 < 64 * 289 := by decide

#print axioms corners
#print axioms obstruction
#print axioms row_fits
#print axioms sizes
end ShiftCheck
