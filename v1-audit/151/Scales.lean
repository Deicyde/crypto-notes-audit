import Std
set_option autoImplicit false

/- Arithmetic for the dyadic scale choice in the audit of Note 151.
   w, g, a and m denote log₂ W, log₂ (1/γ), log₂ K and log₂ M.
   This file does not assume or reprove a shrinkage theorem. -/
namespace MajorityAudit

def w (j : Nat) := 513 + 6204 * j
def g (j : Nat) := 513 + 6228 * j
def a (j : Nat) := 18 + 12 * g j
def K (j : Nat) := 2 ^ a j
def m (j : Nat) := w j + 4 * g j * K j
def B (j : Nat) := 150 + 3 * m j

theorem powers (j : Nat) (hj : 201 ≤ j) :
    12 + 4 * 47 + 1 ≤ j ∧
    513 * (1 + 12 * j) + 4 * (12 * j) = w j ∧
    2 * (12 * j) + w j = g j ∧
    a j = 6174 + 74736 * j ∧
    167 + 20 * 167 = 3507 := by
  unfold a w g
  omega

/-- 1 + 2 price ≤ η K after multiplying by 1/η. -/
theorem loss_budget (j : Nat) :
    2 ^ (12 * j) + 2 * (65536 * 2 ^ (12 * g j)) ≤ K j := by
  have h : 2 ^ (12 * j) ≤ 2 ^ (12 * g j) :=
    Nat.pow_le_pow_right (by decide) (by unfold g; omega)
  unfold K a
  rw [Nat.pow_add 2 18]
  change _ ≤ 262144 * 2 ^ (12 * g j)
  omega

/-- For scale i, the exponents of 1/p and W/p² are at most m. -/
theorem rate (j i : Nat) (hi : i < K j) :
    (2 * i + 1) * g j ≤ w j + 2 * ((2 * i + 1) * g j) ∧
    w j + 2 * ((2 * i + 1) * g j) ≤ m j := by
  constructor
  · omega
  · unfold m
    apply Nat.add_le_add_left
    rw [← Nat.mul_assoc, Nat.mul_comm (4 * g j), ← Nat.mul_assoc, Nat.mul_comm (K j)]
    exact Nat.mul_le_mul_right _ (by omega)

theorem cutoff (j k : Nat) (large : 2 ^ B j ≤ k) :
    10 ^ 45 * (2 ^ m j) ^ 3 ≤ k := by
  unfold B at large
  rw [Nat.pow_add, Nat.mul_comm 3, Nat.pow_mul] at large
  exact Nat.le_trans (Nat.mul_le_mul_right _ (show 10 ^ 45 ≤ 2 ^ 150 by decide)) large

/-- The precise logarithmic loss is at most a constant times j. -/
theorem length_bound (j : Nat) (hj : 201 ≤ j) :
    B j ≤ 2 ^ (6191 + 74736 * j) * j := by
  have first : 150 + 3 * w j ≤ 4 * g j := by unfold w g; omega
  have pos : 1 ≤ K j := Nat.two_pow_pos _
  have lim : g j ≤ 8192 * j := by unfold g; omega
  have hc : 4 * g j ≤ 4 * g j * K j := Nat.le_mul_of_pos_right _ pos
  have factor : 6191 + 74736 * j = 17 + a j := by unfold a g; omega
  refine Nat.le_trans (m := 16 * (g j * K j)) ?_ ?_
  · unfold B m
    rw [Nat.mul_assoc] at hc
    rw [Nat.mul_assoc 4]
    omega
  · rw [factor, Nat.pow_add 2 17, Nat.mul_assoc (2 ^ 17), Nat.mul_comm (2 ^ a j)]
    change 16 * (g j * K j) ≤ 131072 * (j * K j)
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)

theorem pure_power (j : Nat) (hj : 201 ≤ j) :
    B j ≤ 2 ^ (75000 * j) := by
  refine Nat.le_trans (length_bound j hj) ?_
  have h : j ≤ 2 ^ j := Nat.le_of_lt (Nat.lt_two_pow_self)
  refine Nat.le_trans (Nat.mul_le_mul_left _ h) ?_
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

#print axioms powers
#print axioms loss_budget
#print axioms rate
#print axioms cutoff
#print axioms length_bound
#print axioms pure_power
end MajorityAudit

namespace MajorityAudit

/-- The gap-2 call for strict majority works on both parities of n.
    The sharper gap-1 call violates the range condition on even n. -/
theorem threshold_parameters (n : Nat) (hn : 16 ≤ n) :
    let k := n / 2 + 1
    4 * 2 ≤ k ∧ 2 * k ≤ n + 2 ∧
    (n % 2 = 0 → n + 1 < 2 * k) ∧
    ∀ w : Nat, (k ≤ w → n < 2 * w) ∧ (w + 2 ≤ k → 2 * w ≤ n) := by
  dsimp
  refine ⟨by omega, by omega, by omega, fun w => ?_⟩
  omega

/-- On a Boolean cube a nonconstant monotone wire is zero at the bottom
    and one at the top. If both inputs and the output are such wires,
    the gate is either a projection, AND, or OR. -/
theorem binary_cases (op : Bool → Bool → Bool)
    (lo : op false false = false) (hi : op true true = true) :
    (∀ a b, op a b = (a && b)) ∨ (∀ a b, op a b = a) ∨
    (∀ a b, op a b = b) ∨ (∀ a b, op a b = (a || b)) := by
  cases h : op false true <;> cases h' : op true false
  · left; intro a b; cases a <;> cases b <;> simp [lo, hi, h, h']
  · right; left; intro a b; cases a <;> cases b <;> simp [lo, hi, h, h']
  · right; right; left; intro a b; cases a <;> cases b <;> simp [lo, hi, h, h']
  · right; right; right; intro a b; cases a <;> cases b <;> simp [lo, hi, h, h']

#print axioms threshold_parameters
#print axioms binary_cases
end MajorityAudit
