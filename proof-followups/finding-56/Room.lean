import Std

/- Note 211, finding 56. These are the natural-number definitions from
   PartitionRank/Halving/Degrees.lean. The theorem checks the arithmetic
   for all d >= 1 and all step indices, independently of Mathlib. -/
namespace CutoffAudit

def degreeRatio (d : Nat) : Nat := d ^ 2 * 2 ^ (d + 5)
def degreeBound (d i : Nat) : Nat := 2 * degreeRatio d ^ (d - 1 - i)

private theorem square (n : Nat) : n ^ 2 ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h : n < 2 ^ n := Nat.lt_two_pow_self
    rw [Nat.pow_succ 2 n] at ih
    rw [Nat.pow_succ 2 (n + 1), Nat.pow_succ 2 n, Nat.pow_two]
    rw [Nat.pow_two] at ih
    grind

private theorem ratio (d : Nat) : degreeRatio d ≤ 4 ^ (d + 3) := by
  calc
    degreeRatio d ≤ 2 ^ (d + 1) * 2 ^ (d + 5) :=
      Nat.mul_le_mul_right _ (square d)
    _ = 4 ^ (d + 3) := by
      rw [← Nat.pow_add, show 4 = (2 : Nat) ^ 2 from rfl, ← Nat.pow_mul]
      exact congrArg (fun e => 2 ^ e) (by omega)

/-- The large-field threshold pays 64 times the full requirement 2B. -/
theorem margin (d i : Nat) (hd : 1 ≤ d) :
    64 * (2 * degreeBound d i) ≤ 4 ^ ((d + 1) ^ 2) := by
  have expBound : 4 + (d+3) * (d-1-i) ≤ (d+1)^2 := by
    have le := Nat.mul_le_mul_left (d+3) (Nat.sub_le (d-1) i)
    have eq : 4 + (d+3) * (d-1) = (d+1)^2 := by
      cases d with
      | zero => omega
      | succ n => rw [Nat.succ_sub_one, Nat.pow_two]; grind
    omega
  calc
    64 * (2 * degreeBound d i) = 4^4 * (degreeRatio d ^ (d-1-i)) := by
      unfold degreeBound
      rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    _ ≤ 4^4 * (4^(d+3))^(d-1-i) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (ratio d) _)
    _ = 4^(4 + (d+3) * (d-1-i)) := by rw [Nat.pow_add 4 4, Nat.pow_mul 4 (d+3)]
    _ ≤ 4^((d+1)^2) := Nat.pow_le_pow_right (by decide) expBound

/-- The general-field proof uses an extension of degree 2 k^2. -/
theorem extension (d i q : Nat) (hd : 1 ≤ d) (hq : 2 ≤ q) :
    64 * (2 * degreeBound d i) ≤ q ^ (2 * (d + 1) ^ 2) := by
  apply Nat.le_trans (margin d i hd)
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_left hq 2) _

/-- A binary base field with k=2 reaches the ratio 64 exactly. -/
theorem sharp : 64 * (2 * degreeBound 1 0) = 2 ^ (2 * (1 + 1) ^ 2) := by decide

#print axioms margin
#print axioms extension
#print axioms sharp

end CutoffAudit
