noncomputable section
namespace HypercubeSlicing
open Finset Cube
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {ℓ : Fin m → Hyperplane ι} {ν : Law (Fin m → ℕ)}
  {k : Fin m → ℕ} {g : Fin m} {i : ι}

theorem combine_energy {S I A B M : ℝ} (one : S ≤ 1) (hi : 0 ≤ I) (ha : 0 ≤ A)
    (hb : 0 ≤ B) (hm : 0 ≤ M) (edge : 2*S ≤ I + M*A/8) (slab : 3*M ≤ 2*M*B + 16) :
    3*S ≤ 3/2*I + 2*B + A := by
  by_cases small : S ≤ I/2
  · linarith
  have pos : 0 < M := hm.lt_of_ne (by rintro h; rw [← h] at edge; linarith)
  apply le_of_mul_le_mul_left _ pos
  linarith [mul_le_mul_of_nonneg_right slab (sub_nonneg.mpr (le_of_not_ge small)),
    mul_le_mul_of_nonneg_left (show S-I/2 ≤ 1 by linarith) (mul_nonneg hm hb)]

theorem draw_energy (hℓ : MissesVertices ℓ) (hk : AllPositive k)
    (hg : Prefers ℓ i k g) (f : Vertex ι → Fin m) (cut : ∀ x, Sliced ℓ x i → (ℓ (f x)).Slices x i) :
    3 * (weightedBy (P ℓ k)).pr (fun x => Sliced ℓ x i) ≤ 3/2 * Inf i (P ℓ k) +
      2 * Inf i (P ℓ (k - e g)) + ∑ x, energy ℓ i (k - e (f x)) x := by
  let M := quotientSize ℓ i k g / normSq (P ℓ k)
  have pos := normSq_pos (hℓ.P_ne_zero k)
  have hm : 0 ≤ M := div_nonneg (mul_nonneg (sq_nonneg _) (normSq_nonneg _)) pos.le
  refine combine_energy (Law.pr_le_one _ _) (Inf_nonneg _ _) (sum_nonneg fun x _ => energy_nonneg x)
    (Inf_nonneg _ _) hm ?_ ?_
  · let p := fun x => if Sliced ℓ x i then (weightedBy (P ℓ k)).mass x else 0
    have each (x) : p x + p (flipAt i x) ≤
        energy ℓ i k x + M * energy ℓ i (k - e (f x)) x / 8 := by
      have symm : Sliced ℓ (flipAt i x) i ↔ Sliced ℓ x i := by
        simp only [Sliced, Hyperplane.Slices, flipAt_flipAt, mul_comm]
      by_cases h : Sliced ℓ x i
      · simpa only [p, symm, h, if_true, M] using
          endpoint_energy hℓ hk (cut x h) (hg.largest _)
      · simp only [p, symm, h, if_false, add_zero]
        exact add_nonneg (energy_nonneg _) (div_nonneg (mul_nonneg hm (energy_nonneg _)) (by norm_num))
    have all := sum_le_sum (s := univ) fun x _ => each x
    rw [sum_add_distrib, sum_flipAt, sum_add_distrib, sum_energy, ← sum_div, ← mul_sum] at all
    rw [Law.pr_eq_sum, sum_filter, two_mul]
    exact all
  · dsimp only [M]
    field_simp
    linarith [slab_energy hℓ hk g i]

end HypercubeSlicing
end
