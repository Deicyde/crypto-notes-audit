noncomputable section
namespace HypercubeSlicing
open Finset Cube
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {ℓ : Fin m → Hyperplane ι} {ν : Law (Fin m → ℕ)}
  {k : Fin m → ℕ} {g : Fin m} {i : ι}

-- Both signs of the product are handled by the same pair of squares.
theorem cut_energy (a b u v : ℝ) (cut : a * b < 0) :
    (a*u)^2 + (b*v)^2 ≤ (a*u - b*v)^2 + (a-b)^2 * (u-v)^2 / 8 := by
  linarith [sq_nonneg ((a+b)*(u-v)), mul_nonpos_of_nonpos_of_nonneg cut.le (sq_nonneg (u+v))]

-- A tangent bound, valid for every quotient. No threshold on its size.
theorem slab_energy (hℓ : MissesVertices ℓ) (hk : AllPositive k) (g : Fin m) (i : ι) :
    3 * quotientSize ℓ i k g ≤ 2 * quotientSize ℓ i k g * Inf i (P ℓ (k - e g)) + 16 * normSq (P ℓ k) := by
  let Q := P ℓ (k - e g)
  have paired : ∑ x, (3 * (ℓ g).w i ^ 2 * Q x ^ 2 - 16 * ((ℓ g).eval x * Q x)^2) ≤
      ∑ x, 2 * (ℓ g).w i ^ 2 * (Q x - Q (flipAt i x)) ^ 2 := by
    refine sum_le_sum_of_edges i fun x => ?_
    rw [flipAt_flipAt, ← (ℓ g).step_sq x i]
    generalize flipAt i x = y
    linarith [sq_nonneg (((ℓ g).eval x - (ℓ g).eval y) * Q y - 4 * (ℓ g).eval x * Q x),
      sq_nonneg (((ℓ g).eval y - (ℓ g).eval x) * Q x - 4 * (ℓ g).eval y * Q y)]
  simp only [sum_sub_distrib, ← mul_sum, ← P_eq_mul_quotient ℓ hk g, Q] at paired
  rw [quotientSize, Inf, mul_assoc 2, mul_assoc, mul_div_cancel₀ _ (normSq_pos (hℓ.P_ne_zero _)).ne']
  simp only [normSq]
  linarith

def energy (ℓ : Fin m → Hyperplane ι) (i : ι) (k : Fin m → ℕ) (x : Vertex ι) : ℝ :=
  (P ℓ k x - P ℓ k (flipAt i x))^2 / normSq (P ℓ k)

theorem energy_nonneg (x : Vertex ι) : 0 ≤ energy ℓ i k x :=
  div_nonneg (sq_nonneg _) (normSq_nonneg _)

theorem sum_energy (ℓ : Fin m → Hyperplane ι) (i : ι) (k : Fin m → ℕ) :
    ∑ x, energy ℓ i k x = Inf i (P ℓ k) := by simp only [energy, ← sum_div, Inf]

-- Use the true cut for this endpoint, with the maximal quotient as a common upper bound.
theorem endpoint_energy (hℓ : MissesVertices ℓ) (hk : AllPositive k)
    {x : Vertex ι} (s : (ℓ g).Slices x i) {M : ℝ} (best : quotientSize ℓ i k g ≤ M) :
    (weightedBy (P ℓ k)).mass x + (weightedBy (P ℓ k)).mass (flipAt i x) ≤
      energy ℓ i k x + (M / normSq (P ℓ k)) * energy ℓ i (k - e g) x / 8 := by
  have hx := cut_energy _ _ (P ℓ (k - e g) x) (P ℓ (k - e g) (flipAt i x)) s
  rw [(ℓ g).step_sq, ← P_eq_mul_quotient ℓ hk g, ← P_eq_mul_quotient ℓ hk g] at hx
  have pos := normSq_pos (hℓ.P_ne_zero k)
  have bound := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right best pos.le)
    (energy_nonneg (ℓ := ℓ) (i := i) (k := k - e g) x)
  refine le_trans ?_ (add_le_add le_rfl (div_le_div_of_nonneg_right bound (by norm_num : (0:ℝ) ≤ 8)))
  rw [mass_weightedBy (hℓ.P_ne_zero _), mass_weightedBy (hℓ.P_ne_zero _)]
  simp only [energy, quotientSize]
  have q := normSq_pos (hℓ.P_ne_zero (k - e g))
  field_simp
  linarith

-- Moving probability mass along an injective lowering map also works for nonnegative costs.
theorem lower_cost (hν : Admissible ν) (f : (Fin m → ℕ) → Fin m)
    (inj : ∀ k l, AllPositive k → AllPositive l → k - e (f k) = l - e (f l) → k = l)
    (F : (Fin m → ℕ) → ℝ) (nonneg : ∀ k, 0 ≤ F k) :
    (ν.ex fun k => if AllPositive k then F (k - e (f k)) else 0) ≤ 2 * ν.ex F := by
  let S := ν.support.filter AllPositive
  let ψ := fun k => k - e (f k)
  have maps : S.image ψ ⊆ ν.support := by
    intro l hl
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hl
    exact Law.mem_support_iff_pos.mpr (by
      have h := mem_filter.mp hk
      have := hν.mass_le k h.2 (f k)
      dsimp [ψ]
      linarith [Law.mass_pos h.1])
  rw [ν.ex_eq_sum_support, ν.ex_eq_sum_support]
  simp only [mul_ite, mul_zero, ← sum_filter]
  calc _ ≤ 2 * ∑ b ∈ S.image ψ, ν.mass b * F b := by
          rw [sum_image, mul_sum]
          · refine sum_le_sum fun k hk => ?_
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (hν.mass_le _ (mem_filter.mp hk).2 _) (nonneg _)
          · exact fun k hk l hl => inj k l (mem_filter.mp hk).2 (mem_filter.mp hl).2
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg maps (fun b _ _ => mul_nonneg (ν.mass_nonneg b) (nonneg b))) zero_le_two

end HypercubeSlicing
end
