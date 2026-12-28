import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace WordRouting
open Finset

/-- Reuse the literal for coordinate σ(i mod D) in bank i div D.
The permutation may vary with the outside assignment. -/
theorem no_splice (D : ℕ) (σ : ℕ → ℕ)
    (inj : ∀ u v, u < D → v < D → σ u = σ v → u = v)
    (pos : 0 < D) {i j : ℕ}
    (same : σ (i % D) = σ (j % D)) (bank : i / D = j / D) : i = j := by
  have h := inj _ _ (Nat.mod_lt _ pos) (Nat.mod_lt _ pos) same
  calc
    i = i % D + D * (i / D) := (Nat.mod_add_div i D).symm
    _ = j % D + D * (j / D) := by rw [h, bank]
    _ = j := Nat.mod_add_div j D

theorem capacity (nodes D : ℕ) (i : ℕ) (hi : i < nodes) :
    i / D ≤ nodes / D ∧ D * (nodes / D + 1) ≤ nodes + D := by
  refine ⟨Nat.div_le_div_right hi.le, ?_⟩
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm D (nodes / D)]
  exact Nat.add_le_add_right (Nat.div_mul_le_self nodes D) D

/-- The first disagreement, or else a successful comparison. -/
theorem outcomes {D : ℕ} (p : Fin D → Prop) :
    (∀ i, p i) ∨ ∃! i, ¬p i ∧ ∀ j, j < i → p j := by
  classical
  by_cases h : ∀ i, p i
  · exact Or.inl h
  right
  have ex : ∃ i, ¬p i := not_forall.mp h
  let S := univ.filter fun i => ¬p i
  have ne : S.Nonempty := by
    obtain ⟨i,hi⟩ := ex
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let i := S.min' ne
  have fail : ¬p i := (mem_filter.mp (min'_mem S ne)).2
  have before : ∀ j, j < i → p j := by
    intro j hj
    by_contra bad
    exact (not_le_of_gt hj) (min'_le S j (mem_filter.mpr ⟨mem_univ _,bad⟩))
  refine ⟨i,⟨fail,before⟩,fun j hj => ?_⟩
  exact le_antisymm (le_of_not_gt fun h => fail (hj.2 i h))
    (le_of_not_gt fun h => hj.1 (before j h))

/-- Every check uses the same table cell. Empty cells always reject. -/
theorem exact_cell {D : ℕ} (pos : 0 < D) (x : Fin D → Bool)
    (cell : Option (Fin D → Bool)) :
    (∀ i, ∃ y, cell = some y ∧ y i = x i) ↔ cell = some x := by
  cases cell with
  | none =>
    constructor
    · intro h
      obtain ⟨_,e,_⟩ := h ⟨0,pos⟩
      contradiction
    · intro h
      contradiction
  | some y =>
    simp only [Option.some.injEq]
    constructor
    · intro h
      funext i
      obtain ⟨z,rfl,e⟩ := h i
      exact e
    · rintro rfl i
      exact ⟨y,rfl,rfl⟩

/-- dyadic slot sum S(l) = sum over levels of 2^t (l-t). -/
def slots : ℕ → ℕ
  | 0 => 0
  | l+1 => l+1 + 2 * slots l

theorem slot_count (l : ℕ) : slots l + l + 2 = 2^(l+1) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [slots, Nat.pow_succ, ← ih]
    omega

/-- Sparse parity levels inflate the collision probability by less
than two, uniformly in the number of levels. -/
noncomputable def extra : ℕ → ℝ
  | 0 => 1
  | l+1 => extra l * (1+(1/4:ℝ)^(l+1))

theorem inflate (l : ℕ) : extra l ≤ 2-(1/4:ℝ)^l := by
  induction l with
  | zero => simp [extra]; linarith
  | succ l ih =>
    rw [extra, pow_succ]
    refine (mul_le_mul_of_nonneg_right ih (by positivity)).trans ?_
    have h : 0 ≤ (1/4:ℝ)^l := by positivity
    nlinarith [sq_nonneg ((1/4:ℝ)^l)]

theorem collision_budget (near far s t : ℝ)
    (n : near*s ≤ 1/8) (f : far*t ≤ 1/16) :
    near*s + far*t ≤ 3/16 := by linarith

/-- Counts are over a uniform finite set of choices. If the sum of
the numbers of unplaced words is small, one choice halves the capacity. -/
theorem halve {I : Type} [Fintype I] [Nonempty I] (bad : I → ℕ) (r : ℕ)
    (low : 16 * ∑ i, bad i ≤ 3 * Fintype.card I * r) :
    ∃ i, 2 * bad i ≤ r := by
  by_contra none
  have gt (i : I) (_ : i ∈ univ) : r < 2 * bad i :=
    lt_of_not_ge fun h => none ⟨i,h⟩
  have tot := sum_lt_sum_of_nonempty univ_nonempty gt
  rw [sum_const, card_univ, smul_eq_mul, ← mul_sum] at tot
  rw [Nat.mul_assoc] at low
  omega

#print axioms no_splice
#print axioms capacity
#print axioms outcomes
#print axioms exact_cell
#print axioms slot_count
#print axioms inflate
#print axioms collision_budget
#print axioms halve
end WordRouting
