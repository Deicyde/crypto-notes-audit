import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-! Independent algebra for Note 203. The interpretation of the hypotheses
in the truncated matrix ring and the matching lower bound are on paper. -/

namespace Binary203

theorem frobenius_one {R : Type} [Semiring R] [CharP R 2] (x : R) (k : ℕ) :
    (1 + x) ^ (2 ^ k) = 1 + x ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, pow_mul, sq, sq, add_mul, one_mul, mul_add, mul_one,
        ← add_assoc, add_assoc 1, CharTwo.add_self_eq_zero, add_zero]

theorem two_involutions {G : Type} [Group G] [Fintype G] (a b : G)
    (generate : ∀ g : G, g ∈ Subgroup.closure ({a, b} : Set G))
    (ha : a * a = 1) (hb : b * b = 1) (N : ℕ) (pos : 0 < N)
    (hr : (a * b) ^ N = 1) : Fintype.card G ≤ 2 * N := by
  let r := a * b
  let normal := fun x : G => ∃ k : ℕ, x = r ^ k ∨ x = r ^ k * a
  have step (x y : G) (hy : y ∈ ({a, b} : Set G)) (hx : normal x) : normal (x * y) := by
    rcases hx with ⟨k, rfl | rfl⟩ <;> rcases Set.mem_insert_iff.mp hy with rfl | hy
    · exact ⟨k, Or.inr rfl⟩
    · obtain rfl := Set.mem_singleton_iff.mp hy
      refine ⟨k + (N - 1), Or.inr ?_⟩
      have h : r ^ (k + (N - 1) + 1) = r ^ k := by
        rw [Nat.add_assoc, Nat.sub_add_cancel pos, pow_add, show r ^ N = 1 from hr, mul_one]
      rw [← h, pow_succ, mul_assoc, show r * y = a by simp [r, mul_assoc, hb]]
    · exact ⟨k, Or.inl (by rw [mul_assoc, ha, mul_one])⟩
    · obtain rfl := Set.mem_singleton_iff.mp hy
      exact ⟨k+1, Or.inl (by rw [mul_assoc, pow_succ])⟩
  have all (g : G) : normal g := by
    refine Subgroup.closure_induction_right (p := fun x _ => normal x)
      ⟨0, Or.inl (pow_zero _).symm⟩ (fun x _ y hy => step x y hy) ?_ (generate g)
    intro x _ y hy hx
    have inv : y⁻¹ = y := by
      apply inv_eq_of_mul_eq_one_right
      rcases Set.mem_insert_iff.mp hy with rfl | hy
      · exact ha
      · rw [Set.mem_singleton_iff.mp hy]
        exact hb
    rw [inv]
    exact step x y hy hx
  let f := fun p : Bool × Fin N => if p.1 then r ^ p.2.val * a else r ^ p.2.val
  have surj : Function.Surjective f := by
    intro g
    obtain ⟨k, h⟩ := all g
    have hmod : r ^ (k % N) = r ^ k := (pow_eq_pow_mod k hr).symm
    rcases h with h | h
    · exact ⟨(false, ⟨k % N, Nat.mod_lt k pos⟩), hmod.trans h.symm⟩
    · exact ⟨(true, ⟨k % N, Nat.mod_lt k pos⟩), (congrArg (· * a) hmod).trans h.symm⟩
  simpa using Fintype.card_le_of_surjective f surj

-- A faithful representation may include the two triangular counter blocks.
theorem bound {G R : Type} [Group G] [Fintype G] [Semiring R] [CharP R 2]
    (a b : G) (generate : ∀ g : G, g ∈ Subgroup.closure ({a, b} : Set G))
    (ha : a * a = 1) (hb : b * b = 1) (ρ : G →* R) (faithful : Function.Injective ρ)
    (x : R) (h : ρ (a * b) = 1 + x) (k : ℕ) (nil : x ^ (2 ^ k) = 0) :
    Fintype.card G ≤ 2 ^ (k + 1) := by
  rw [pow_succ, Nat.mul_comm]
  apply two_involutions a b generate ha hb _ (Nat.pow_pos (by decide))
  apply faithful
  rw [map_pow, h, frobenius_one, nil, add_zero, map_one]

-- For m = 2^k - 1, the preceding bound gives log₂ M ≤ k+1.
theorem growth (C k : ℕ) (lo : 4 ≤ k) (big : C + 2 ≤ k) :
    C * (k + 1) < 2 ^ k - 1 := by
  have h : k * k ≤ 2 ^ k := by
    clear big
    induction k, lo using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ]
      nlinarith
  have h' := Nat.mul_le_mul_right (k+1) big
  have h'' : C * (k + 1) + 1 < 2 ^ k := by nlinarith
  omega

#print axioms frobenius_one
#print axioms two_involutions
#print axioms bound
#print axioms growth

end Binary203
