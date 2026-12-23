import Std

namespace Applications

/-- A single threshold for both coefficients, with the original size bound. -/
def Linear : Prop :=
  ∀ A q n : Nat, 2^(max 3 (A + q)) ≤ n →
    q * (n.log2 + 1) + 2 ≤ 2^(n.log2 + 1) ∧
    (A + q) * (n.log2 + 1) + 2 ≤ 2^(n.log2 + 1) ∧
    n^q ≤ 2^(q * (n.log2 + 1))

/-- The second branch includes every natural size from two on. -/
def Power : Prop :=
  ∀ r n : Nat, 1 ≤ r → 2 ≤ n →
    2^(4 * n.log2) + 2 ≤ 2^(8 * r * n.log2) ∧ n ≤ 2^(4 * n.log2)

/-- The same application rule works throughout the indicated ranges. -/
def Transfer : Prop :=
  ∀ (P : Nat → Nat → Prop) (M A q r : Nat), 1 ≤ r →
    (∀ m b : Nat, M ≤ m → b + 2 ≤ 2^m → P m b) →
    ∀ n : Nat, 2^(max M (max 3 (A+q))) ≤ n →
      P (n.log2 + 1) (q * (n.log2 + 1)) ∧
      P (n.log2 + 1) ((A+q) * (n.log2 + 1)) ∧
      P (8*r*n.log2) (2^(4*n.log2))

end Applications
