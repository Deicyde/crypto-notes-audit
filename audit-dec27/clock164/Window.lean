import Std

namespace Clock164.Window

variable {D L h R t i b : Nat}

/-- The number of offsets is the ceiling of D/L. -/
theorem bounds (hD : 1 ≤ D) (hL : 2 ≤ L) (hh : h = (D + L - 1) / L) :
    1 ≤ h ∧ h ≤ D ∧ (h - 1) * L < D ∧ D ≤ h * L ∧
    D ≤ 2 * (D - h + 1) ∧ (h - 1) * L ≤ 2 * (D - h + 1) := by
  have upper : h * L ≤ D + L - 1 := hh ▸ Nat.div_mul_le_self _ _
  have lower : D + L - 1 < h * L + L := by
    rw [hh]
    exact Nat.lt_div_mul_add (by omega)
  have gap : (h - 1) * L < D := by rw [Nat.sub_mul, Nat.one_mul]; omega
  have half := Nat.mul_le_mul_left (h - 1) hL
  have hp : 1 ≤ h := by
    apply Nat.le_of_not_lt
    intro hbad
    have heq : h = 0 := by omega
    rw [heq, Nat.zero_mul] at lower
    omega
  omega

/-- Under the finite time bound, the input to the clock cannot wrap. -/
theorem no_wrap (ht : t ≤ R * D) (hi : i < h) (hh : h ≤ D) (hb : b ≤ D) :
    (t + i + b) % ((R + 3) * (D + 1)) = D % ((R + 3) * (D + 1)) ↔
      t + i + b = D := by
  have eq : (R + 3) * (D + 1) = R * D + 3 * D + (R + 3) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
  have small : t + i + b < (R + 3) * (D + 1) := by omega
  have target : D < (R + 3) * (D + 1) := by omega
  rw [Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt target]

/-- If a residue matches, this offset has exactly one admissible b. -/
theorem match_iff (ht : t ≤ R * D) (hi : i < h) (hh : h ≤ D) :
    (1 ≤ b ∧ b ≤ D ∧
      (t + i + b) % ((R + 3) * (D + 1)) = D % ((R + 3) * (D + 1))) ↔
    i < D - t ∧ b = D - t - i := by
  by_cases hb : b ≤ D
  · rw [no_wrap ht hi hh hb]
    omega
  · omega

/-- List all offsets with an admissible (positive, bounded) complement. -/
def hits (D h t : Nat) : List Nat :=
  (List.range h).filter fun i => decide (1 ≤ D - t - i ∧ D - t - i ≤ D)

theorem mem_hits (ht : t ≤ R * D) (hh : h ≤ D) :
    i ∈ hits D h t ↔ i < h ∧ ∃ b : Nat, 1 ≤ b ∧ b ≤ D ∧
      (t + i + b) % ((R + 3) * (D + 1)) = D % ((R + 3) * (D + 1)) := by
  simp only [hits, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨hi, hlo, _⟩
    exact ⟨hi, D - t - i, (match_iff ht hi hh).mpr ⟨by omega, rfl⟩⟩
  · rintro ⟨hi, b, hb⟩
    have hmatch := (match_iff ht hi hh).mp hb
    omega

theorem hits_eq (D h t : Nat) : hits D h t = List.range (min h (D - t)) := by
  induction h with
  | zero => simp [hits]
  | succ h ih =>
    unfold hits at ih ⊢
    rw [List.range_succ, List.filter_append, ih]
    by_cases hi : h < D - t
    · rw [Nat.min_eq_left (by omega : h ≤ D - t),
          Nat.min_eq_left (by omega : h + 1 ≤ D - t), List.range_succ]
      simp <;> omega
    · rw [Nat.min_eq_right (by omega : D - t ≤ h),
          Nat.min_eq_right (by omega : D - t ≤ h + 1)]
      simp <;> omega

theorem count (D h t : Nat) : (hits D h t).length = min h (D - t) := by
  rw [hits_eq, List.length_range]

theorem empty_after (h : Nat) (ht : D ≤ t) : hits D h t = [] := by
  rw [hits_eq, Nat.sub_eq_zero_of_le ht, Nat.min_zero, List.range_zero]

theorem full_iff (hp : 1 ≤ h) (hh : h ≤ D) :
    (hits D h t).length = h ↔ t < D - h + 1 := by
  rw [count]
  omega

/-- Exactly the times in the exceptional interval used by Wait.window. -/
theorem partial_iff (hh : h ≤ D) :
    (0 < (hits D h t).length ∧ (hits D h t).length < h) ↔
      ∃ j ∈ List.range (h - 1), t = D - h + 1 + j := by
  simp only [count, List.mem_range]
  constructor
  · intro hpart
    exact ⟨t - (D - h + 1), by omega, by omega⟩
  · rintro ⟨j, hj, rfl⟩
    omega

theorem ramp_count (hh : h ≤ D) (j : Nat) :
    (hits D h (D - h + 1 + j)).length = h - 1 - j := by
  rw [count]
  omega

end Clock164.Window

#print axioms Clock164.Window.bounds
#print axioms Clock164.Window.no_wrap
#print axioms Clock164.Window.match_iff
#print axioms Clock164.Window.mem_hits
#print axioms Clock164.Window.hits_eq
#print axioms Clock164.Window.count
#print axioms Clock164.Window.empty_after
#print axioms Clock164.Window.full_iff
#print axioms Clock164.Window.partial_iff
#print axioms Clock164.Window.ramp_count
