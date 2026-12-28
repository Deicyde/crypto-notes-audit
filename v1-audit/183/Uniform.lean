import Std

namespace Uniform183
open Std Lean.Grind
variable {A : Type} [CommRing A] [LE A] [LT A] [IsLinearOrder A]
  [LawfulOrderLT A] [OrderedRing A]

theorem partition (K : Nat) (h : 2 ≤ K) :
    1 ≤ K/2 ∧ K%2 ≤ 1 ∧ 2*(K/2)+K%2 = K ∧ K ≤ 3*(K/2) := by omega

/-- Direct price for the finitely many small K. -/
theorem direct {K j e a σ : A} (hk : K ≤ 3*j) (he : 0 < e) (ha : 6*a = e*e)
    (small : e*j ≤ 2) : K*σ-e ≤ K*(σ-a) := by
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left hk (show 0 ≤ e by grind)
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left (show e*K ≤ 6 by grind) (show 0 ≤ e by grind)
  have haK : 6*a*K = e*e*K := by rw [ha]
  grind

/-- Price of the six-part construction including the leftover enumeration. -/
theorem grouped {K j t e a σ : A} (split : K = 2*j+t) (hk : K ≤ 3*j) (hK : 0 ≤ K)
    (ht : 0 ≤ t) (one : t ≤ 1) (he : 0 < e) (cap : e ≤ 1) (ha : 6*a = e*e)
    (floor : 2 ≤ σ) (large : 2 ≤ e*j) :
    3*t+j*(2*σ-e) ≤ K*(σ-a) := by
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left hk (show 0 ≤ e by grind)
  have h2 := OrderedRing.mul_le_mul_of_nonneg_right cap (show 0 ≤ e*K by
    exact OrderedRing.mul_nonneg (by grind) hK)
  have h3 := OrderedRing.mul_le_mul_of_nonneg_left floor ht
  have hσ : K*σ = (2*j+t)*σ := by rw [split]
  have haK : 6*a*K = e*e*K := by rw [ha]
  grind

/-- Raise the prices of all calls by at most the same factor. -/
theorem reprice (lo hi : Nat → A) (extra s : A) (calls : List Nat)
    (scalar : s ≤ extra*s)
    (bound : ∀ x ∈ calls, hi x ≤ extra * lo x) :
    s + (calls.map hi).sum ≤ extra * (s + (calls.map lo).sum) := by
  induction calls with
  | nil => simp only [List.map_nil, List.sum_nil]; grind
  | cons x xs ih =>
    have h := ih (fun y hy => bound y (by simp [hy]))
    have hx := bound x (by simp)
    simp only [List.map_cons, List.sum_cons]
    grind

omit [LE A] [LT A] [IsLinearOrder A] [LawfulOrderLT A] [OrderedRing A] in
/-- The final price exponent after increasing each charge by its own power. -/
theorem shift {K σ τ a b r : A} (half : 2*b = a) (ratio : σ*r = b) :
    K*(σ-b) + K*(1-r)*(τ-σ) = K*τ*(1-r) ∧
    K*(σ-a) + K*b = K*(σ-b) := by
  have h : K*(σ*r) = K*b := by rw [ratio]
  have h' : K*(2*b) = K*a := by rw [half]
  grind

#print axioms partition
#print axioms direct
#print axioms grouped
#print axioms reprice
#print axioms shift
end Uniform183
