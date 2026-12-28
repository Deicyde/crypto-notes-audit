import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-! The thirty nonconstant inputs to the five-bit threshold form
fifteen complementary pairs. The successful tests for an affine function
are two possible sums on each edge of a six-vertex complete graph. -/

namespace Affine209
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
noncomputable section

def Z (a : ℝ) : ℤ := if a = 0 then 1 else 0
def P (a : ℝ) : ℤ := if 0 < a then 1 else 0
def N (a : ℝ) : ℤ := if a < 0 then 1 else 0

theorem trichotomy (a : ℝ) : Z a + P a + N a = 1 := by
  unfold Z P N
  split_ifs <;> first | decide | linarith (config := {splitNe := true})

theorem opposite (a b : ℝ) :
    Z (a+b) ≤ Z a * Z b + P a * N b + N a * P b := by
  unfold Z P N
  split_ifs <;> first | decide | linarith (config := {splitNe := true})

def pair (z : V → ℝ) (d : ℝ) (i j : V) : ℤ :=
  if i = j then 0 else Z (z i + z j) + Z (z i + z j - d)

def tally (z : V → ℝ) (d : ℝ) : ℤ := ∑ i, ∑ j, pair z d i j

theorem unmatched (hcard : Fintype.card V = 6) (z : V → ℝ) {d : ℝ} (hd : d ≠ 0) :
    tally z d ≤ 30 := by
  have single (i j : V) : pair z d i j ≤ (1:ℤ) - if j = i then 1 else 0 := by
    unfold pair Z
    by_cases h : i = j
    · subst j; simp
    · simp only [ite_eq_right h, ite_eq_right (Ne.symm h)]
      split_ifs <;> first | decide | exfalso; apply hd; linarith
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => single i j).trans ?_
  simp [sum_sub_distrib, hcard]

theorem paired (z : V → ℝ) :
    tally z 0 + 2 * (∑ i, Z (z i)) ≤
      2 * ((∑ i, Z (z i)) * (∑ i, Z (z i)) +
        (∑ i, P (z i)) * (∑ i, N (z i)) + (∑ i, N (z i)) * (∑ i, P (z i))) := by
  have single (i j : V) :
      pair z 0 i j + (if j = i then 2 * Z (z i) else 0) ≤
        2 * (Z (z i) * Z (z j) + P (z i) * N (z j) + N (z i) * P (z j)) := by
    by_cases h : i = j
    · subst j
      simp only [pair, ite_true, zero_add]
      unfold Z P N
      split_ifs <;> decide
    · simp only [pair, ite_eq_right h, ite_eq_right (Ne.symm h), add_zero, sub_zero]
      linarith [opposite (z i) (z j)]
  have total := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => single i j
  simpa only [tally, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ← mul_sum, ← sum_mul] using total

theorem counts (a b c t : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ne : a < 6) (sum : a + b + c = 6) (bound : t + 2*a ≤ 2*(a*a+b*c+c*b)) :
    t ≤ 40 ∧ (t = 40 → a = 5) := by
  by_cases h : a = 5
  · have h' : b = 0 ∨ c = 0 := by omega
    rcases h' with rfl | rfl <;> subst a <;> simp at bound <;> omega
  · have hl : a ≤ 4 := by omega
    have sq : (b+c)^2 = (6-a)^2 := by rw [show b+c=6-a by omega]
    have ht : t ≤ 36 := by nlinarith [sq_nonneg (b-c), mul_nonneg ha (show 0 ≤ 4-a by omega)]
    omega

theorem sharp (hcard : Fintype.card V = 6) (z : V → ℝ) (d : ℝ)
    (hne : d = 0 → ∃ i, z i ≠ 0) :
    tally z d ≤ 40 ∧ (tally z d = 40 → d = 0 ∧ ∃! i, z i ≠ 0) := by
  by_cases hd : d = 0
  · subst d
    obtain ⟨i,hi⟩ := hne rfl
    let A := univ.filter fun j => z j = 0
    let B := univ.filter fun j => z j ≠ 0
    have tot : #B + #A = 6 := by
      simpa [A, B, add_comm, hcard] using card_filter_add_card_filter_not (s := univ) (fun j => z j = 0)
    have pos : 0 < #B := card_pos.mpr ⟨i,by simp [B,hi]⟩
    have eq : (∑ i, Z (z i)) = (#A : ℤ) := by simp [Z, A]
    have all : (∑ i, Z (z i)) + (∑ i, P (z i)) + (∑ i, N (z i)) = 6 := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      simp [trichotomy,hcard]
    have bp : 0 ≤ ∑ i, P (z i) := sum_nonneg fun i _ => by unfold P; split <;> decide
    have bn : 0 ≤ ∑ i, N (z i) := sum_nonneg fun i _ => by unfold N; split <;> decide
    have b := counts _ _ _ _ (by rw [eq]; omega) bp bn (by omega) all (paired z)
    refine ⟨b.1,fun he => ⟨rfl,?_⟩⟩
    have := b.2 he
    obtain ⟨j,hj⟩ := card_eq_one.mp (show #B = 1 by omega)
    have hit (k : V) : z k ≠ 0 ↔ k = j := by
      have hb : k ∈ B ↔ k = j := by simp [hj]
      simpa [B] using hb
    exact ⟨j,(hit j).mpr rfl,fun k hk => (hit k).mp hk⟩
  · have := unmatched hcard z hd
    omega

#print axioms opposite
#print axioms paired
#print axioms counts
#print axioms sharp
end
end Affine209
