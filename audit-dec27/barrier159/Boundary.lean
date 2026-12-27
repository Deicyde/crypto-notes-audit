import Std

/- The finite parts of the exact-width argument in README.md. -/
namespace Barrier159

/-- Sum of levels 1 through j, corresponding to totalDeficit. -/
def area (D : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => area D j + D (j + 1)

/-- Every level through J+1 rises by at least the common tail count. -/
theorem pointwise (D : Nat → Nat) (J T A : Nat)
    (rise : ∀ j, j ≤ J → D j + T ≤ D (j + 1)) (bound : D (J + 1) ≤ A)
    (j : Nat) (hj : j ≤ J + 1) :
    j * T ≤ D j ∧ D j + (J + 1) * T ≤ A + j * T := by
  have aux (a b : Nat) (hab : a ≤ b) (hb : b ≤ J + 1) :
      D a + b * T ≤ D b + a * T := by
    induction b with
    | zero => have : a = 0 := by omega
              subst a
              exact Nat.le_refl _
    | succ b ih =>
      by_cases h : a = b + 1
      · subst a; exact Nat.le_refl _
      · have := ih (by omega) (by omega)
        have := rise b (by omega)
        rw [Nat.succ_mul]
        omega
  have lo := aux 0 j (Nat.zero_le _) hj
  have hi := aux j (J+1) hj (Nat.le_refl _)
  rw [Nat.zero_mul] at lo
  omega

/-- T * J * (J+1) is bounded both by twice the spent area and twice the remaining area. -/
theorem two_sides (D : Nat → Nat) (J T A : Nat)
    (rise : ∀ j, j ≤ J → D j + T ≤ D (j + 1)) (bound : D (J + 1) ≤ A) :
    J * (J + 1) * T ≤ 2 * area D J ∧
    J * (J + 1) * T + 2 * area D J ≤ 2 * (J * A) := by
  have aux (k : Nat) (hk : k ≤ J) :
      k * (k + 1) * T ≤ 2 * area D k ∧
      2 * area D k + 2 * (k * ((J+1) * T)) ≤ 2 * (k * A) + k * (k + 1) * T := by
    induction k with
    | zero => simp [area]
    | succ k ih =>
      obtain ⟨hl, hu⟩ := ih (by omega)
      obtain ⟨lo, hi⟩ := pointwise D J T A rise bound (k+1) (by omega)
      have ident : (k+1) * (k+1+1) * T = k * (k+1) * T + (k+1)*T + (k+1)*T := by
        rw [Nat.mul_succ (k+1) (k+1), Nat.succ_mul k (k+1), Nat.add_mul, Nat.add_mul]
      rw [area, ident, Nat.succ_mul k ((J + 1) * T), Nat.succ_mul k A]
      omega
  obtain ⟨hl, hu⟩ := aux J (Nat.le_refl _)
  rw [← Nat.mul_assoc J (J+1) T] at hu
  omega

def clip (n : Nat) (z : Int) : Int := min (max (z + 27) 0) (10 * (n : Int) + 27)
def credit (n : Nat) (z : Int) : Int := 27 * z + 10 * clip n z
def Step (n : Nat) (z w : Int) : Prop :=
  w + 27 ≤ z ∧ ((z < 0 ∨ 10 * (n : Int) ≤ z) → w + 37 ≤ z)

theorem credit_step (n : Nat) (z w : Int) (h : Step n z w) :
    credit n w + 999 ≤ credit n z := by
  unfold credit clip
  obtain ⟨h, h'⟩ := h
  by_cases outside : z < 0 ∨ 10 * (n : Int) ≤ z
  · have := h' outside
    omega
  · omega

theorem run_cost (n t : Nat) (z : Nat → Int)
    (ok : ∀ i, i < t → Step n (z i) (z (i+1))) :
    credit n (z t) + 999 * (t : Int) ≤ credit n (z 0) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have := ih fun i hi => ok i (by omega)
    have := credit_step _ _ _ (ok t (by omega))
    omega

theorem no_run (n : Nat) (big : 4 ≤ n) (z : Nat → Int)
    (start : z 0 ≤ 20 * (n : Int)) (finish : -(10 * (n : Int)) ≤ z n)
    (ok : ∀ i, i < n → Step n (z i) (z (i+1))) : False := by
  have budget := run_cost n n z ok
  unfold credit clip at budget
  omega

/-- The r candidates assigned as zeroes of a row, without variable-divisor arithmetic. -/
def shift (m row j : Nat) : Nat :=
  if row + j < m then row + j else row + j - m

def unshift (m c j : Nat) : Nat :=
  if j ≤ c then c - j else m + c - j

theorem rows (m r : Nat) (hr : r ≤ m) (row : Fin m) :
    (∀ j : Fin r, shift m row j < m) ∧
    ∀ i j : Fin r, shift m row i = shift m row j → i = j := by
  constructor
  · intro j
    unfold shift
    split <;> omega
  · intro i j h
    unfold shift at h
    split at h <;> split at h <;> omega

/-- At least r distinct rows vanish on each candidate, even when r=m. -/
theorem columns (m r : Nat) (hr : r ≤ m) (c : Fin m) :
    ∃ f : Fin r → Fin m, (∀ i j, f i = f j → i = j) ∧
      ∀ i, shift m (f i) i = c.val := by
  have small (j : Fin r) : unshift m c j < m := by unfold unshift; split <;> omega
  refine ⟨fun j => ⟨_, small j⟩, ?_, ?_⟩
  · intro i j h
    have h' : unshift m c i = unshift m c j := congrArg Fin.val h
    unfold unshift at h'
    split at h' <;> split at h' <;> omega
  · intro i
    change shift m (unshift m c i) i = c.val
    unfold shift unshift
    split <;> split <;> omega

/-- Five affine-linear diagonal entries on the coefficients of a binary quadratic. -/
def diag (x y z : Int) : List Int :=
  [z - 3*y + 2*x, z - 6*y + 11*x - 6, z - 9*y + 26*x - 24,
   z - 7*y + 12*x, z - 5*y + 4*x]

def nonzeroEntries (t : Int) : Nat :=
  ((diag t (t*t) (t*t*t)).filter (fun entry => entry != 0)).length

theorem five_forms :
    [0,1,2,3,4,5].map nonzeroEntries = [2,2,2,2,2,5] := by decide

#print axioms five_forms
#print axioms pointwise
#print axioms two_sides
#print axioms credit_step
#print axioms run_cost
#print axioms no_run
#print axioms rows
#print axioms columns
end Barrier159
