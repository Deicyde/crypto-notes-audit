import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/- The dimension count for a translation-equivariant Hilbert space isometry.
   No rank theorem for groups is imported or assumed. -/
namespace Audit142
open scoped InnerProductSpace
variable {H E : Type} [Group H] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {k d : ℕ}

theorem column (b : HilbertBasis (Fin d × H) ℝ E) (x : E) :
    (∑ j : Fin d, ∑' g : H, ‖⟪x, b (j,g)⟫_ℝ‖ ^ 2) = ‖x‖ ^ 2 := by
  have hs := b.summable_inner_mul_inner x x
  have ht := b.tsum_inner_mul_inner x x
  rw [hs.tsum_prod, tsum_fintype, real_inner_self_eq_norm_sq] at ht
  refine Eq.trans ?_ ht
  refine Finset.sum_congr rfl fun j _ => tsum_congr fun g => ?_
  rw [real_inner_comm (b (j,g)) x, Real.norm_eq_abs, sq_abs, pow_two]

theorem row (v : Fin k × H → E) (hv : Orthonormal ℝ v) (x : E) :
    (∑ i : Fin k, ∑' g : H, ‖⟪v (i,g), x⟫_ℝ‖ ^ 2) ≤ ‖x‖ ^ 2 := by
  have hs := hv.inner_products_summable x
  have ht := hv.tsum_inner_products_le x
  rw [hs.tsum_prod, tsum_fintype] at ht
  exact ht

/-- b is the target basis. v is the image of the source basis. Translation
by the inverse group element moves the second coordinate to the identity. -/
theorem dimension (b : HilbertBasis (Fin d × H) ℝ E) (v : Fin k × H → E)
    (hv : Orthonormal ℝ v)
    (translate : ∀ (i : Fin k) (j : Fin d) (g : H),
      ⟪v (i,1), b (j,g)⟫_ℝ = ⟪v (i,g⁻¹), b (j,1)⟫_ℝ) : k ≤ d := by
  have entry (i : Fin k) (j : Fin d) :
      (∑' g : H, ‖⟪v (i,1), b (j,g)⟫_ℝ‖ ^ 2) =
        ∑' g : H, ‖⟪v (i,g), b (j,1)⟫_ℝ‖ ^ 2 := by
    refine Eq.trans ?_ ((Equiv.inv H).tsum_eq
      (fun g : H => ‖⟪v (i,g), b (j,1)⟫_ℝ‖ ^ 2))
    exact tsum_congr fun g => by dsimp; rw [translate]; rfl
  have le : (k : ℝ) ≤ (d : ℝ) := calc
    (k : ℝ) = ∑ i : Fin k, ∑ j : Fin d, ∑' g : H,
          ‖⟪v (i,1), b (j,g)⟫_ℝ‖ ^ 2 := by simp only [column, hv.norm_eq_one]; simp
    _ = ∑ j : Fin d, ∑ i : Fin k, ∑' g : H,
          ‖⟪v (i,g), b (j,1)⟫_ℝ‖ ^ 2 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => entry i j
    _ ≤ ∑ j : Fin d, ‖b (j,1)‖ ^ 2 := Finset.sum_le_sum fun j _ => row v hv _
    _ = (d : ℝ) := by simp [b.orthonormal.norm_eq_one]
  exact_mod_cast le

/-- An isometry commuting with translations cannot decrease multiplicity. -/
theorem obstruction {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (a : HilbertBasis (Fin k × H) ℝ F) (b : HilbertBasis (Fin d × H) ℝ E)
    (V : F →ₗᵢ[ℝ] E) (R : H → F ≃ₗᵢ[ℝ] F) (S : H → E ≃ₗᵢ[ℝ] E)
    (hr : ∀ g i h, R g (a (i,h)) = a (i,h * g))
    (hs : ∀ g j h, S g (b (j,h)) = b (j,h * g))
    (equiv : ∀ g x, S g (V x) = V (R g x)) : k ≤ d := by
  refine dimension b (V ∘ a) (V.orthonormal_comp_iff.mpr a.orthonormal) ?_
  intro i j g
  simp only [Function.comp_apply]
  rw [← (S g⁻¹).inner_map_map, equiv, hr, hs, one_mul, mul_inv_cancel]

/-- A cocycle vanishing on generators vanishes on all words. -/
theorem generators {G : Type} [Group G]
    (s : Fin d → G) (gen : Subgroup.closure (Set.range s) = ⊤)
    (shift : G → H → H) (c : G → H → ℝ)
    (law : ∀ g g' h, c (g * g') h = c g h + c g' (shift g h))
    (unit : ∀ h, c 1 h = 0) (zero : ∀ j h, c (s j) h = 0) :
    ∀ g h, c g h = 0 := by
  intro g
  have mem : g ∈ Subgroup.closure (Set.range s) := gen.symm ▸ Subgroup.mem_top g
  refine Subgroup.closure_induction (p := fun y _ => ∀ h, c y h = 0) ?_ unit ?_ ?_ mem
  · rintro y ⟨j,rfl⟩
    exact zero j
  · intro y z _ _ hy hz h
    rw [law, hy, hz, add_zero]
  · intro y _ hy h
    have e := law y⁻¹ y h
    rw [inv_mul_cancel, unit, hy, add_zero] at e
    exact e.symm

set_option maxHeartbeats 850000 in
/-- The only square summable vector constant in each H-coordinate is zero. -/
theorem no_fixed [Infinite H] (a : HilbertBasis (Fin k × H) ℝ E) (x : E)
    (fixed : ∀ i h, ⟪a (i,h), x⟫_ℝ = ⟪a (i,1), x⟫_ℝ) : x = 0 := by
  apply a.repr.injective
  ext ⟨i,h⟩
  rw [a.repr_apply_apply, a.repr_apply_apply, inner_zero_right, fixed]
  have inj : Function.Injective (fun g : H => (i,g)) :=
    fun _ _ e => congrArg Prod.snd e
  have sm := (a.orthonormal.inner_products_summable x).comp_injective inj
  change Summable (fun g : H => ‖⟪a (i,g), x⟫_ℝ‖ ^ 2) at sm
  simp only [fixed] at sm
  have e := (summable_const_iff (β := H) (‖⟪a (i,1), x⟫_ℝ‖ ^ 2)).mp sm
  simpa using e

/-- On an element h of the i-th factor, the h-coordinate of the cocycle
is the difference of coordinates h and 1 of the i-th source vector. -/
theorem injective [Infinite H] {G F : Type} [Group G]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (a : HilbertBasis (Fin k × H) ℝ E) (T : E →ₗ[ℝ] F)
    (s : Fin d → G) (gen : Subgroup.closure (Set.range s) = ⊤)
    (shift : G → H → H) (inc : Fin k → H → G) (c : E → G → H → ℝ)
    (law : ∀ x g g' h, c x (g * g') h = c x g h + c x g' (shift g h))
    (unit : ∀ x h, c x 1 h = 0)
    (readout : ∀ x, T x = 0 → ∀ j h, c x (s j) h = 0)
    (factor : ∀ x i h, c x (inc i h) h = ⟪a (i,h), x⟫_ℝ - ⟪a (i,1), x⟫_ℝ) :
    Function.Injective T := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have zero := generators s gen shift (c x) (law x) (unit x) (readout x hx)
  exact no_fixed a x (fun i h => sub_eq_zero.mp ((factor x i h).symm.trans (zero _ _)))

#print axioms generators
#print axioms no_fixed
#print axioms injective
#print axioms column
#print axioms row
#print axioms dimension
#print axioms obstruction
end Audit142
