import Std

namespace Decode184

/-- The bisection factor times b is strictly below b + J / 2^65. -/
theorem bisectionMargin {b J cost : Nat}
    (small : b < 2^24 * J) (factor : 2^89 * cost ≤ (2^89 + 1) * b) :
    2^65 * cost < 2^65 * b + J := by omega

/-- The multiplicative margin used with the sparse denominator. -/
theorem sparsityMargin : (2^93 + 1) * (2^96 + 1) * (2^92 - 1) < (2 : Nat)^93 * 2^96 * 2^92 := by
  decide

/-- Normalized quantities use a common positive denominator D. The four
    conditional violation probabilities are a,b,c,t and v is their mixture.
    d is disagreement with the best signed characters after scattering. -/
theorem mixTests {D a b c t v d bad0 bad1 rho : Nat}
    (weights : 512 * v = 390 * a + 33 * b + 88 * c + t)
    (affine : d ≤ a)
    (complement : bad0 ≤ b + 2 * d)
    (product : 2 * D + bad1 ≤ 8 * c + 2 * bad0 + 16 * d)
    (constraint : rho ≤ 2 * t + 11 * (bad0 + bad1) + 44 * d) :
    44 * D + rho + 252 * d + 11 * (bad0 + bad1) ≤ 1024 * v := by omega

/-- For the better of the two global signs, the error fraction is s/D
    and the variance is 4 s(D-s)/D². -/
theorem orientation {s d D : Nat} (pos : 0 < D) (choose : 2 * s ≤ D)
    (variance : 4 * s * (D - s) ≤ 8 * d * D) : s ≤ 4 * d := by
  have h : D ≤ 2 * (D - s) := by omega
  have q := Nat.mul_le_mul_left s h
  rw [← Nat.mul_assoc s, Nat.mul_comm s 2, Nat.mul_assoc 2] at q
  rw [Nat.mul_assoc 4, Nat.mul_assoc 8] at variance
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_assoc]
  omega

def diff {α : Type} (xs : List α) (a b : α → Bool) : Nat :=
  (xs.map fun x => if a x = b x then 0 else 1).sum

theorem triangle {α : Type} (xs : List α) (a b c : α → Bool) :
    diff xs a c ≤ diff xs a b + diff xs b c := by
  induction xs with
  | nil => simp [diff]
  | cons x xs ih =>
    simp only [diff, List.map_cons, List.sum_cons] at *
    cases ha : a x <;> cases hb : b x <;> cases hc : c x <;> simp <;> omega

/-- A misdecoded valid block costs at least a quarter of a block of errors,
    even in case of a tie. 'target' includes the global and local signs. -/
theorem wrongNearest {α : Type} {xs : List α} {target observed chosen : α → Bool}
    (half : xs.length = 2 * diff xs target chosen)
    (best : diff xs observed chosen ≤ diff xs target observed) :
    xs.length ≤ 4 * diff xs target observed := by
  have := triangle xs target observed chosen
  omega

/-- r is the rejection of the table read directly from the signs.
    lost counts positions where that table differs from the auxiliary one. -/
theorem directRejection {D v rho d bad s lost r : Nat}
    (mix : 44 * D + rho + 252 * d + 11 * bad ≤ 1024 * v)
    (signs : s ≤ 4 * d) (nearest : lost ≤ bad + 4 * s)
    (queries : r ≤ rho + 11 * lost) :
    r + 44 * D ≤ 1024 * v := by omega

theorem belowHalfGap {D v r : Nat} (pass : r + 44 * D ≤ 1024 * v)
    (graph : 2^63 * v < (22 * 2^54 + 1) * D) :
    2^53 * r < D := by omega

#print axioms bisectionMargin
#print axioms sparsityMargin
#print axioms mixTests
#print axioms orientation
#print axioms triangle
#print axioms wrongNearest
#print axioms directRejection
#print axioms belowHalfGap

end Decode184
