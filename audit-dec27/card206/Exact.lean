import Necessity
import Support
import Coins

/- Eliminate the unknown locations of the errors, then transfer the result
   to Theorem 1.2 under the large-cardinal-index alternative. -/
noncomputable section
namespace Audit206
open Finset RealLDC Real
open scoped Cardinal

variable {𝔽 : Type} [RCLike 𝔽] {k n q d : ℕ} {ρ : ℝ}
  {C : (Fin k → 𝔽) →ₗ[𝔽] Fin n → 𝔽}

theorem hit (h : CardinalTest q ρ C) (prior : ∀ t < d, ℵ_ (t : Ordinal) < Cardinal.mk 𝔽)
    (j : Fin k) (Z : Finset (Fin n)) (hz : (Z.card : ℝ) ≤ ρ * n)
    (V : Finset (Fin k → 𝔽)) (size : V.card ≤ d) (one : ∀ v ∈ V, v j = 1) :
    ∃ σ ∈ Options q Z, ∀ v ∈ V, ∃ i ∈ σ, C v i ≠ 0 := by
  classical
  by_contra! no
  obtain ⟨v,hv,_⟩ := no ∅ (by simp [Options])
  obtain ⟨t,eq⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr ⟨v,hv⟩).ne'
  have ec : Fintype.card ↥V = t + 1 := (Fintype.card_coe V).trans eq
  let e := Fintype.equivFinOfCardEq ec
  apply (prior t (by omega)).not_ge
  apply h j Z hz t (fun i => (e.symm i).val)
  refine ⟨fun i => one _ (e.symm i).property,fun σ hσ => ?_⟩
  obtain ⟨x,hx,invisible⟩ := no σ hσ
  refine ⟨e ⟨x,hx⟩,?_⟩
  simp only [Equiv.symm_apply_apply]
  exact invisible

theorem at_first_index (h : CardinalTest q ρ C) (size : Cardinal.mk 𝔽 ≤ ℵ_ (d : Ordinal))
    (prior : ∀ t < d, ℵ_ (t : Ordinal) < Cardinal.mk 𝔽) : PointwiseSuccess q ρ C := by
  classical
  let E := {Z : Finset (Fin n) // (Z.card : ℝ) ≤ ρ * n}
  have per (j : Fin k) (Z : E) :=
    linear_lists C j (Options q Z.val) ⟨∅, by simp [Options]⟩ d size
      (hit h prior j Z.val Z.property)
  choose A small localA ok using per
  let B (j : Fin k) (σ : Finset (Fin n)) (w : Fin n → 𝔽) := ⋃ Z : E, A j Z σ w
  have count (j σ w) : (B j σ w).Countable := Set.countable_iUnion fun Z => small j Z σ w
  have locality (j σ w w') (eq : ∀ i ∈ σ, w i = w' i) : B j σ w = B j σ w' :=
    Set.iUnion_congr fun Z => localA j Z σ w w' eq
  choose D good using fun j => sample_lists (B j) (count j) (locality j) q
  refine ⟨D,fun x j w close => ?_⟩
  let Z : E := ⟨univ.filter (fun i => w i ≠ C x i),close⟩
  obtain ⟨σ,⟨avoid,cap⟩,found⟩ := ok j Z x
  apply good j σ cap w (x j)
  apply Set.mem_iUnion.mpr
  refine ⟨Z,?_⟩
  rw [localA j Z σ w (C x) (fun i hi => by
    by_contra ne
    exact disjoint_left.mp avoid hi (mem_filter.mpr ⟨mem_univ i,ne⟩))]
  exact found

/-- An exact finite-direction criterion, with arbitrary (possibly
    nonmeasurable) branch functions as in the pinned decoder type. -/
theorem exact_test : PointwiseSuccess q ρ C ↔ CardinalTest q ρ C := by
  classical
  refine ⟨required,fun h => ?_⟩
  by_cases finiteIndex : ∃ t : ℕ, Cardinal.mk 𝔽 ≤ ℵ_ (t : Ordinal)
  · exact at_first_index h (Nat.find_spec finiteIndex)
      (fun _ ht => lt_of_not_ge (Nat.find_min finiteIndex ht))
  · exact from_uniform (to_uniform (fun t => lt_of_not_ge fun le => finiteIndex ⟨t,le⟩) h)

theorem same_length (L : LengthBound) (q : ℕ) (hq : 2 ≤ q) :
    ∃ c > (0 : ℝ), ∀ (F : Type) [RCLike F] (k n : ℕ) (ρ : ℝ) (C : (Fin k → F) →ₗ[F] Fin n → F),
      (∀ d : ℕ, ℵ_ (d : Ordinal) < Cardinal.mk F) → PointwiseSuccess q ρ C → 4 * q ≤ ρ * k →
      c * logb 2 (ρ * k / q) ^ (q / (q - 1) : ℝ) / logb 2 (logb 2 (ρ * k / q)) ≤ logb 2 n := by
  obtain ⟨c,hc,main⟩ := L q hq
  exact ⟨c,hc,fun F _ k n ρ C large h => main F k n ρ C ((unbounded_index large).mp h)⟩

#print axioms hit
#print axioms at_first_index
#print axioms exact_test
#print axioms same_length
end Audit206
