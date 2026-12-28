noncomputable section
namespace HypercubeSlicing
open Finset Cube
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {ℓ : Fin m → Hyperplane ι} {ν : Law (Fin m → ℕ)}

-- The shift depending on the vertex is injective for each fixed endpoint.
theorem charge_edges (hν : Admissible ν) (ℓ : Fin m → Hyperplane ι) (i : ι) (f : Vertex ι → Fin m) :
    (ν.ex fun k => ∑ x, if AllPositive k then energy ℓ i (k - e (f x)) x else 0) ≤
      2 * ν.ex fun k => Inf i (P ℓ k) := by
  simp only [← sum_energy ℓ i, Law.ex_sum, mul_sum]
  exact sum_le_sum fun x _ => lower_cost hν (fun _ => f x) (fun _ _ hk hl => eq_of_sub_e_eq hk hl)
    (fun k => energy ℓ i k x) (fun _ => energy_nonneg x)

theorem pr_sliced_le (hℓ : MissesVertices ℓ) (hν : Admissible ν) (i : ι) :
    (experiment ℓ ν).pr (fun (k, x) => AllPositive k ∧ Sliced ℓ x i) ≤ 5/2 * ν.ex fun k => Inf i (P ℓ k) := by
  rw [experiment, Law.pr_bind]
  simp only [Law.pr_map]
  cases isEmpty_or_nonempty (Fin m) with
  | inl empty =>
    have none (x) : ¬ Sliced ℓ x i := fun h => isEmptyElim h.choose
    simpa [none] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 5/2)
      (ν.ex_nonneg _ fun k => Inf_nonneg i (P ℓ k))
  | inr ne =>
    choose g best using exists_prefers ℓ i
    choose! f slices using fun x (h : Sliced ℓ x i) => show ∃ t, (ℓ t).Slices x i from h
    let I := fun k => Inf i (P ℓ k)
    let B := fun k => if AllPositive k then I (k - e (g k)) else 0
    let A := fun k => ∑ x, if AllPositive k then energy ℓ i (k - e (f x)) x else 0
    have global : ν.ex B ≤ 2 * ν.ex I := lower_cost hν g
      (fun k l hk hl => eq_of_same_partner hℓ hk hl (best k) (best l)) I (fun _ => Inf_nonneg _ _)
    have localBound : ν.ex A ≤ 2 * ν.ex I := charge_edges hν ℓ i f
    have total : 3 * (ν.ex fun k => (weightedBy (P ℓ k)).pr (fun x => AllPositive k ∧ Sliced ℓ x i)) ≤
        3/2 * ν.ex I + 2 * ν.ex B + ν.ex A := by
      rw [← Law.ex_const_mul, ← Law.ex_const_mul, ← Law.ex_const_mul, ← Law.ex_add, ← Law.ex_add]
      refine ν.ex_mono fun k => ?_
      by_cases hk : AllPositive k
      · simpa only [hk, true_and, A, B, I, if_true] using draw_energy hℓ hk (best k) f slices
      · simpa [hk, A, B, I] using mul_nonneg (by norm_num : (0:ℝ) ≤ 3/2) (Inf_nonneg i (P ℓ k))
    change _ ≤ 5/2 * ν.ex I
    linarith

end HypercubeSlicing
end
