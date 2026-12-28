import Std

namespace Paired185

/-- Count the fibres whose relative error exceeds 1/k. Each row
has the same length n. -/
def high (n k : Nat) (rows : List Nat) : Nat :=
  (rows.filter (fun r => decide (n < k*r))).length

theorem markov (n k : Nat) (rows : List Nat) :
    high n k rows * n ≤ k * rows.sum := by
  induction rows with
  | nil => simp [high]
  | cons x xs ih =>
    unfold high at *
    rw [List.sum_cons, Nat.mul_add]
    by_cases h : n < k*x
    · simp only [List.filter_cons, h, decide_true, ↓reduceIte, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    · simp only [List.filter_cons, h, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega

/-- There are m rows and n columns with w entries per cell.
The high-row and high-column subsets form a rectangle. -/
theorem overlap (n m w en : Nat) (row col : List Nat)
    (r : row.sum = en) (c : col.sum = en) (tiny : 2^17 * en ≤ m*n*w)
    (pos : 0 < m*n*w) :
    32*(high (n*w) 16 row * high (m*w) 256 col * w) ≤ en := by
  have a := markov (n*w) 16 row
  have b := markov (m*w) 256 col
  rw [r] at a
  rw [c] at b
  have bound := Nat.mul_le_mul_left 32 (Nat.mul_le_mul a b)
  have t := Nat.mul_le_mul_right en tiny
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = 32*(high (n*w) 16 row*(n*w) * (high (m*w) 256 col*(m*w))) := by ac_rfl
    _ ≤ 32*(16*en*(256*en)) := bound
    _ = 2^17*en*en := by rw [show (2:Nat)^17 = 32*(16*256) by decide]; ac_rfl
    _ ≤ m*n*w*en := t
    _ = _ := Nat.mul_comm _ _

/-- Every erroneous target is either in a low row, in a low column,
or in the product of the two exceptional sets. -/
theorem split (bad rowHigh colHigh : Bool) :
    bad.toNat ≤ (bad && !rowHigh).toNat + (bad && !colHigh).toNat +
       (rowHigh && colHigh).toNat := by
  cases bad <;> cases rowHigh <;> cases colHigh <;> decide

/-- A sole error in an addition identity forces rejection. -/
theorem additive {X Y : Type} [Add X] [Add Y] (f g : X → Y) (v w : X)
    (add : g v + g w = g (v+w)) (bad : f v ≠ g v)
    (good₁ : f w = g w) (good₂ : f (v+w) = g (v+w))
    (cancel : ∀ a b c : Y, a+c = b+c → a = b) :
    f v + f w ≠ f (v+w) := by
  intro h
  rw [good₁, good₂, ← add] at h
  exact bad (cancel _ _ _ h)

/-- A correct reference point contradicts an erroneous original. -/
theorem consistency {X : Type} {f g y : X} (bad : f ≠ g) (agree : y = g) : f ≠ y :=
  fun h => bad (h.trans agree)

/-- In one column, multiply the ten collision bounds by the common
denominator and use the low-density cutoff. -/
theorem low_column (n e hits : Nat) (pos : 0 < n) (low : 256*e ≤ n)
    (mix : 2^20 * hits * n ≤ 2^20 * e * e + e * n) :
    2^20 * hits ≤ 4097 * e := by
  have he := Nat.mul_le_mul_right e low
  rw [Nat.mul_comm n e, Nat.mul_assoc 256] at he
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_assoc (2^20) e] at mix
  rw [Nat.mul_assoc 4097]
  omega

/-- Scale all counts to the same denominator. R and C count errors
on low rows and on low columns. Y is the rectangle bound. -/
theorem refine_error (E R C Y rowReject degreeReject : Nat)
    (cover : E ≤ R+C+Y) (small : 32*Y ≤ E)
    (localTest : 7*R ≤ 8*rowReject)
    (degreeTest : 7*2^17*C ≤ 2^20*degreeReject + 10*4097*C) :
    4*E ≤ 5*(rowReject+degreeReject) := by omega

#print axioms markov
#print axioms overlap
#print axioms split
#print axioms additive
#print axioms consistency
#print axioms low_column
#print axioms refine_error
end Paired185
