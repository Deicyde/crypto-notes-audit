import Std

/-!
Cost of guarding the input pins in the proof-search construction.
There are s addresses of width ℓ, and A literal occurrences in the table
including its default entries. Of these occurrences, d are the input pins.
This file checks the arithmetic once the clause families have been counted.
-/
namespace Signs174.Cost

variable {n s A d ℓ : Nat}

/-- Width at most three on the c occupied addresses, two literals elsewhere. -/
theorem table_bounds {c L : Nat} (pins : d ≤ L) (width : L ≤ 3*c)
    (used : c ≤ n) (fits : c ≤ s) :
    d ≤ L + 2*(s-c) ∧ L + 2*(s-c) ≤ 2*s+n := by
  omega

def pointers (n s : Nat) := 64 * (n*s)^2

def oldLength (n s A ℓ : Nat) :=
  pointers n s * (ℓ+6) + 4*s*A * (ℓ+3)

def clauses (n s A d : Nat) :=
  pointers n s + 4*s*(A-d) + 8*s*d + (4*d+2)

def newLength (n s A d ℓ : Nat) :=
  pointers n s * (ℓ+6) + 4*s*(A-d) * (ℓ+3) + 8*s*d * (ℓ+4) + (10*d+4)

def extra (s d ℓ : Nat) := 4*s*d * (ℓ+5) + 10*d+4

private theorem twice (s d : Nat) : 8*s*d = 2*(4*s*d) := by
  rw [← Nat.mul_assoc 2, ← Nat.mul_assoc 2]

theorem clause_count (pins : d ≤ A) :
    clauses n s A d = pointers n s + 4*s*(A+d) + (4*d+2) := by
  have h := Nat.mul_add (4*s) (A-d) d
  rw [Nat.sub_add_cancel pins] at h
  unfold clauses
  rw [twice, Nat.mul_add (4*s) A]
  omega

theorem exact_increase (pins : d ≤ A) :
    newLength n s A d ℓ = oldLength n s A ℓ + extra s d ℓ := by
  have h := Nat.mul_add (4*s) (A-d) d
  rw [Nat.sub_add_cancel pins] at h
  unfold newLength oldLength extra
  rw [twice, h, Nat.add_mul (4*s*(A-d)), Nat.mul_assoc 2 (4*s*d),
      Nat.mul_add (4*s*d) ℓ 3, Nat.mul_add (4*s*d) ℓ 4, Nat.mul_add (4*s*d) ℓ 5]
  omega

/-- Three lines for the common false literal, four per pin and two per
    selected guarded leaf copy. -/
theorem covers_preamble (s d ℓ : Nat) : 3 + 4*d + 8*d*s ≤ extra s d ℓ := by
  have h : 8*d*s = 2*(4*s*d) := by
    rw [Nat.mul_assoc 8, Nat.mul_comm d, ← Nat.mul_assoc 8, twice]
  unfold extra
  rw [h, Nat.mul_add (4*s*d) ℓ]
  omega

theorem retains_112 {lines : Nat} (pins : d ≤ A)
    (short : lines ≤ 112 * oldLength n s A ℓ) :
    lines + (3 + 4*d + 8*d*s) ≤ 112 * newLength n s A d ℓ := by
  rw [exact_increase pins]
  have := covers_preamble s d ℓ
  omega

theorem clauses_le (positive : 1 ≤ n) (pins : d ≤ A) (bits : d ≤ n)
    (table : A ≤ 2*s+n) (room : 4*n^3 ≤ s) :
    clauses n s A d ≤ (64*n^2+12)*s^2 := by
  have four : 4*n ≤ s :=
    Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.le_self_pow (by decide : 3 ≠ 0) n)) room
  have h := Nat.mul_le_mul_left (2*s) (show 2*(A+d) ≤ 5*s by omega)
  rw [Nat.mul_left_comm (2*s) 2, Nat.mul_left_comm (2*s) 5,
      ← Nat.mul_assoc 2 (2*s), ← Nat.mul_assoc 5 (2*s),
      ← Nat.mul_assoc 2 2 s, ← Nat.mul_assoc 5 2 s] at h
  have leaf : 4*s*(A+d) ≤ 10*s^2 := by
    rw [Nat.pow_two, ← Nat.mul_assoc 10]
    exact h
  have square := Nat.le_self_pow (by decide : 2 ≠ 0) s
  rw [clause_count pins, pointers, Nat.mul_pow, ← Nat.mul_assoc 64, Nat.add_mul]
  omega

/-- The original upper envelope on the number of literal occurrences. -/
theorem original_envelope (positive : 1 ≤ n) (pins : d ≤ A) (bits : d ≤ n)
    (table : A ≤ 2*s+n) (room : 4*n^3 ≤ s) :
    newLength n s A d ℓ ≤ (64*n^2+12)*s^2*(ℓ+6) := by
  apply Nat.le_trans _ (Nat.mul_le_mul_right (ℓ+6) (clauses_le positive pins bits table room))
  have a := Nat.mul_le_mul_left (4*s*(A-d)) (show ℓ+3 ≤ ℓ+6 by omega)
  have b := Nat.mul_le_mul_left (8*s*d) (show ℓ+4 ≤ ℓ+6 by omega)
  have c := Nat.mul_le_mul_left (4*d+2) (show 3 ≤ ℓ+6 by omega)
  unfold newLength clauses
  rw [Nat.add_mul _ (4*d+2), Nat.add_mul _ (8*s*d), Nat.add_mul _ (4*s*(A-d))]
  omega

end Signs174.Cost

#print axioms Signs174.Cost.table_bounds
#print axioms Signs174.Cost.clause_count
#print axioms Signs174.Cost.exact_increase
#print axioms Signs174.Cost.covers_preamble
#print axioms Signs174.Cost.retains_112
#print axioms Signs174.Cost.clauses_le
#print axioms Signs174.Cost.original_envelope
