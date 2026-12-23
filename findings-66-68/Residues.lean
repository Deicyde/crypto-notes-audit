import Std

/- Standalone exact checks for the probability denominators and the finite
   Fourier indices in Note 207. Counts are unnormalized integers. -/
namespace Residues

abbrev Triple := Int × Int × Int

-- Class sizes by weight modulo 3. Each new bit either preserves or advances r.
def totals : Nat → Triple
  | 0 => (1, 0, 0)
  | n + 1 =>
    let (a,b,c) := totals n
    (a+c,b+a,c+b)

-- Even weight minus odd weight in each class. Appending a one reverses sign.
def signs : Nat → Triple
  | 0 => (1, 0, 0)
  | n + 1 =>
    let (a,b,c) := signs n
    (a-c,b-a,c-b)

theorem three_bits : totals 3 = (2,3,3) ∧ signs 3 = (0,-3,3) := by decide

theorem sizes (k : Nat) :
    let t := totals (3 + 6*k)
    t.2.1 = t.2.2 ∧ t.1 + 1 = t.2.1 ∧ 3*t.2.1 = (2:Int)^(3 + 6*k) + 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 3 + 6*(k+1) = 3 + 6*k + 6 by omega]
    generalize 3 + 6*k = n at *
    dsimp only at ih ⊢
    simp only [Nat.add_succ, Nat.add_zero, totals, Int.pow_succ] at *
    generalize totals n = t at *
    obtain ⟨a,b,c⟩ := t
    dsimp only at ih ⊢
    omega

theorem signed (k : Nat) :
    signs (3 + 6*k) = (0, -3 * (-27:Int)^k, 3 * (-27:Int)^k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 3 + 6*(k+1) = 3 + 6*k + 6 by omega]
    generalize 3 + 6*k = n at *
    simp only [Nat.add_succ, Nat.add_zero, signs, ih, Int.pow_succ,
      Prod.mk.injEq]
    omega

-- In the squared conditional comparison t = 2^n. After cancellation
-- one needs 27 t² > 16 (t+1)², and t ≥ 8 suffices.
theorem strict_gap (t : Nat) (ht : 8 ≤ t) :
    16*((t+1)*(t+1)) < 27*(t*t) := by
  have h := Nat.mul_le_mul_right t ht
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

-- Distance in units of 1/96 between 1/3 and j/32 on the unit circle.
def dist (j : Nat) := min ((128 - 3*j) % 96) ((64 + 3*j) % 96)

theorem modes : ∀ j : Fin 32, j.val % 2 = 1 →
    (j.val = 11 ∧ dist j.val = 1 ∧ 3*j.val % 32 = 1) ∨
    (j.val = 9 ∧ dist j.val = 5 ∧ 3*j.val % 32 = 27) ∨
    7 ≤ dist j.val := by decide +kernel

theorem best_shifts : ∀ s : Fin 32,
    (13*(2*s.val+1) % 32 = 1 ∨ 13*(2*s.val+1) % 32 = 31) ↔
    (s.val = 2 ∨ s.val = 13 ∨ s.val = 18 ∨ s.val = 29) := by decide +kernel

#print axioms three_bits
#print axioms sizes
#print axioms signed
#print axioms strict_gap
#print axioms modes
#print axioms best_shifts
end Residues
