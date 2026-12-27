import Froberg.GrowthOfQuotients.Semicontinuity

/-!
The exceptional parameters can be chosen independently of both real numbers
in the estimate. Every possible pair of dimensions that could violate some
estimate can be excluded by using just one estimate with a positive margin.
-/
namespace Froberg.Dual.Audit
open Module Filter
universe u
variable {F M : Type u} [Field F] [Infinite F] [AddCommGroup M] [Module F M]

theorem uniform_defect {σ Λ : Type} [Fintype σ] (v : σ → End F M) (T : Submodule F M)
    [FiniteDimensional F T] (S : Finset Λ) (y : F → Λ → End F M)
    (hy : ∀ l ∈ S, IsPolynomial fun s => y s l) (k : Λ → ℕ) (s₀ : F) (j : ℕ) :
    ∀ᶠ s in cofinite, ∀ μ b : ℝ, 0 ≤ μ →
      DefectLE v (moduloPowers T S (y s₀) k) j μ b →
      DefectLE v (moduloPowers T S (y s) k) j μ b := by
  let I := Fin (finrank F T + 1) × Fin (finrank F (lowerBy v j T) + 1)
  have each (d : I) : ∀ᶠ s in cofinite,
      ∀ P ≤ moduloPowers T S (y s) k, dim P = (d.1.val : ℝ) →
      dim (lowerBy v j P) = (d.2.val : ℝ) → ∀ μ b : ℝ, 0 ≤ μ →
      DefectLE v (moduloPowers T S (y s₀) k) j μ b →
      dim P ≤ μ * dim (lowerBy v j P) + b := by
    by_cases bad : ∃ μ b : ℝ, 0 ≤ μ ∧ DefectLE v (moduloPowers T S (y s₀) k) j μ b ∧
        μ * (d.2.val : ℝ) + b < (d.1.val : ℝ)
    · obtain ⟨μ, b, hμ, h, gap⟩ := bad
      let ε : ℝ := ((d.1.val : ℝ) - (μ * (d.2.val : ℝ) + b)) / 2
      have pos : 0 < ε := half_pos (sub_pos.mpr gap)
      filter_upwards [eventually_defectLE v T S y hy k s₀ hμ h pos] with s hs
      intro P hP a c
      have bound := hs P hP
      rw [a, c] at bound
      dsimp [ε] at bound
      exfalso
      linarith
    · exact Eventually.of_forall fun _ P _ a c μ b hμ h => by
        rw [a, c]
        exact le_of_not_gt fun gt => bad ⟨μ, b, hμ, h, gt⟩
  filter_upwards [Filter.eventually_all.2 each] with s hs
  intro μ b hμ h P hP
  have sub : P ≤ T := hP.trans (moduloPowers_le T S (y s) k)
  let d : I := (⟨finrank F P, Nat.lt_succ_of_le (Submodule.finrank_mono sub)⟩,
    ⟨finrank F (lowerBy v j P), Nat.lt_succ_of_le (Submodule.finrank_mono (lowerBy_mono v j sub))⟩)
  exact hs d P hP rfl rfl μ b hμ h

#print axioms uniform_defect
end Froberg.Dual.Audit
