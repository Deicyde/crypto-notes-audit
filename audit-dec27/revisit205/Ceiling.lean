import Base

noncomputable section
namespace Revisit205
open Finset ThreeQueryLCC

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [DecidableEq A] [Nonempty A]
  {q : ℕ} {ρ ε : ℝ} {C : Set (ι → A)} {m : ℕ}

omit [DecidableEq ι] [Nonempty A] in
/-- At a common received word a deterministic output can be right only once. -/
theorem average_ceiling (hm : 0 < m) (i : ι) (X : Fin m → ι → A) (y : ι → A)
    (mem : ∀ j, X j ∈ C) (near : ∀ j, (hammingDist (X j) y : ℝ) ≤ ρ * Fintype.card ι)
    (different : Function.Injective (fun j => X j i)) (h : IsCorrectableOnAverage q ρ ε C) :
    1 - ε ≤ 1 / (m : ℝ) := by
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨T,_,best⟩ := h i (law fun j => (X j,y)) (fun p hp => by
    obtain ⟨j,rfl⟩ := mem_support_law.mp hp
    exact ⟨mem j,near j⟩)
  rw [pr_law,pr_unif,Fintype.card_fin] at best
  apply best.trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have one : #{j | T.run y = X j i} ≤ 1 := by
    refine card_le_one.mpr fun j hj k hk => different ?_
    exact (mem_filter.mp hj).2.symm.trans (mem_filter.mp hk).2
  exact_mod_cast one

/-- Keep the endpoint when converting arbitrary coins to finite input priors. -/
theorem coins_ceiling (hm : 0 < m) (i : ι) (X : Fin m → ι → A) (y : ι → A)
    (mem : ∀ j, X j ∈ C) (near : ∀ j, (hammingDist (X j) y : ℝ) ≤ ρ * Fintype.card ι)
    (different : Function.Injective (fun j => X j i)) (h : IsLCCWithAnyCoins q ρ ε C) :
    1 - ε ≤ 1 / (m : ℝ) := by
  by_contra! gt
  obtain ⟨e,larger,still⟩ := exists_between (lt_sub_comm.mp gt)
  exact (lt_sub_comm.mp still).not_ge
    (average_ceiling hm i X y mem near different (h.onAverage larger))

abbrev Five := ZMod 5

/-- Rows of coefficients of the five quadratics, in descending order. -/
def witness5 (j : Fin 5) (i : Fin 5) : Five :=
  let a : Five := ![3,1,3,2,4] j
  let b : Five := ![3,4,1,1,4] j
  a * (i.val : Five) ^ 2 + b * (i.val : Five) + j.val

def cube5 (i : Fin 5) : Five := (i.val : Five) ^ 3

theorem at_target5 : ∀ j : Fin 5, witness5 j 0 = j.val := by decide

theorem on_radius5 : ∀ j : Fin 5, hammingDist (witness5 j) cube5 = 2 := by decide

theorem no_advantage5 (D : Set (Fin 5 → Five)) (mem : ∀ j, witness5 j ∈ D)
    (h : IsLCCWithAnyCoins q (2 / 5) ε D) : ¬ BeatsGuessing Five ε := by
  have inj : Function.Injective (fun j => witness5 j 0) := by
    intro j k e
    change witness5 j 0 = witness5 k 0 at e
    rw [at_target5,at_target5] at e
    exact (show ∀ a b : Fin 5, (a.val : Five) = b.val → a = b by decide) j k e
  have bound := coins_ceiling (by decide : 0 < 5) 0 witness5 cube5 mem
    (by intro j; rw [on_radius5, Fintype.card_fin]; norm_num) inj h
  rw [BeatsGuessing,Nat.card_eq_fintype_card,show Fintype.card Five = 5 by decide]
  exact bound.not_gt

#print axioms average_ceiling
#print axioms coins_ceiling
#print axioms at_target5
#print axioms on_radius5
#print axioms no_advantage5
end Revisit205
