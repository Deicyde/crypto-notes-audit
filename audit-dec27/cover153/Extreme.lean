import Std
namespace Cover153

/-- Two sides of one strategy edge. The omitted coordinate i belongs
    to both incidence sets D, E. -/
theorem size_floor (v d e w : Nat) (both : v+1 ≤ d+e)
    (dx : d ≤ w) (dy : e ≤ w) : (v+2)/2 ≤ w := by omega

theorem equality (k d e : Nat) (both : 2*k ≤ d+e) (dx : d ≤ k)
    (dy : e ≤ k) : d = k ∧ e = k := by omega

theorem exchanged {V : Type} (D E : V → Prop) (i : V)
    (cover : ∀ j, D j ∨ E j) (hi : E i)
    (single : ∀ j, D j → E j → j = i) (j : V) :
    E j ↔ ¬D j ∨ j = i := by
  constructor
  · intro yes
    exact (Classical.em (D j)).elim (fun h => .inr (single j h yes)) Or.inl
  · rintro (no | rfl)
    · exact (cover j).resolve_left no
    · exact hi

theorem lower (v d : Nat) (h : v+1 ≤ 2*d) : 2^v < 8^d := by
  have e : 8^d = 2^(3*d) := by rw [Nat.pow_mul]
  rw [e]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

/-- At the balanced input threshold the first opposite-sign resolution
    without a second complementary pair produces width v-1. -/
theorem dual (v t : Nat) (lo : 2 ≤ t) (hi : t+3 ≤ v) :
    v-t ≤ v-2 ∧ t+1 ≤ v-2 ∧ (v-t-1)+(t+1-1) = v-1 := by omega

theorem balanced (v : Nat) (h : 5 ≤ v) : 2 ≤ v/2 ∧ v/2+3 ≤ v ∧
    max (v-v/2) (v/2+1) = (v+2)/2 := by omega

#print axioms size_floor
#print axioms equality
#print axioms exchanged
#print axioms lower
#print axioms dual
#print axioms balanced
end Cover153
