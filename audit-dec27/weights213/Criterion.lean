import Profile

namespace Weights213

/-- c i counts the positions of valuation i. Only indices below a are used. -/
def count (c : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => count c j + c j

def weight (p : Nat) (c : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => weight p c j + p^j * c j

def plusUnit (W : Nat → Nat) (j : Nat) := W j + if j = 0 then 0 else 1

variable {p a : Nat} {c W : Nat → Nat}

theorem profile (p a : Nat) (c : Nat → Nat) : Valid p a (weight p c) := by
  refine ⟨rfl, ?_⟩
  intro j _
  rw [weight, Nat.add_sub_cancel_left]
  exact ⟨Nat.le_add_right .., ⟨c j, rfl⟩⟩

theorem counts_bound (pos : 0 < p) (c : Nat → Nat) (j : Nat) :
    count c j ≤ weight p c j := by
  induction j with
  | zero => exact Nat.le_refl 0
  | succ j ih =>
    rw [count, weight]
    apply Nat.add_le_add ih
    have := Nat.mul_le_mul_right (c j) (Nat.one_le_pow j p pos)
    rwa [Nat.one_mul] at this

theorem augment (valid : Valid p a W) : Valid p a (plusUnit W) := by
  refine ⟨by simp [plusUnit, valid.empty], ?_⟩
  intro j hj
  obtain ⟨le, div⟩ := valid.steps j hj
  by_cases hj0 : j = 0
  · subst j
    simp [plusUnit, Nat.le_trans le (Nat.le_add_right (W 1) 1)]
  · simp only [plusUnit, ite_eq_right hj0, Nat.succ_ne_zero, ite_false]
    rw [Nat.add_sub_add_right]
    exact ⟨by omega, div⟩

theorem criterion (pos : 0 < p)
    (many : ∀ j, 0 < j → j ≤ a → 2*(p^j-1)-1 ≤ count c j) :
    Packed p a 1 (weight p c) ∧ Enough p a 2 (plusUnit (weight p c)) := by
  constructor
  · apply (packing_iff pos (profile p a c)).2
    intro j le
    by_cases j0 : j = 0
    · simp [j0]
    have cnt := counts_bound pos c j
    have budget := many j (by omega) le
    omega
  · intro j le
    by_cases j0 : j = 0
    · simp [j0]
    have cnt := counts_bound pos c j
    have budget := many j (by omega) le
    rw [plusUnit, ite_eq_right j0]
    omega

/-- Two top profiles fit with at most one repeated unit position.
Both use at least one unit, so any prescribed unit can be shared. -/
theorem share_one (primeSize : 2 ≤ p) (power : 1 ≤ a)
    (many : ∀ j, 0 < j → j ≤ a → 2*(p^j-1)-1 ≤ count c j) :
    ∃ K L, Valid p a K ∧ Valid p a L ∧ K a = p^a-1 ∧ L a = p^a-1 ∧
      0 < K 1 ∧ 0 < L 1 ∧
      ∀ j, j < a → (K (j+1)-K j) + (L (j+1)-L j) ≤
        p^j * c j + if j = 0 then 1 else 0 := by
  have pos : 0 < p := by omega
  have enough := (criterion pos many).2
  obtain ⟨K, R, validK, kEnd, first, rem, room⟩ :=
    split (m := 1) pos (augment (profile p a c)) enough
  obtain ⟨L, D, validL, lEnd, second, extra, _⟩ :=
    split (m := 0) pos rem room
  have ku := full_prefix pos validK kEnd 1 power
  have lu := full_prefix pos validL lEnd 1 power
  rw [Nat.pow_one] at ku lu
  refine ⟨K, L, validK, validL, kEnd, lEnd, by omega, by omega, ?_⟩
  intro j hj
  have a0 := first j (by omega)
  have a1 := first (j+1) hj
  rw [second j (by omega)] at a0
  rw [second (j+1) hj] at a1
  rw [plusUnit, weight, ite_eq_right (Nat.succ_ne_zero j)] at a1
  rw [plusUnit] at a0
  have km := (validK.steps j hj).1
  have lm := (validL.steps j hj).1
  have em := (extra.steps j hj).1
  split <;> split at a0 <;> omega

theorem disjoint_two (pos : 0 < p)
    (many : ∀ j, 0 < j → j ≤ a → 2*(p^j-1) ≤ count c j) :
    Packed p a 2 (weight p c) := by
  apply (packing_iff pos (profile p a c)).2
  intro j le
  by_cases j0 : j = 0
  · simp [j0]
  exact Nat.le_trans (many j (by omega) le) (counts_bound pos c j)

#print axioms profile
#print axioms counts_bound
#print axioms augment
#print axioms criterion
#print axioms share_one
#print axioms disjoint_two

end Weights213
