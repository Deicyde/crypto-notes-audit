import Compress
import Orbit

/-!
From a finite-field module over a free subgroup to detection in the
coinvariants of two finite-index subgroups of the ambient group.
-/

noncomputable section
namespace WallFinite

open scoped MonoidAlgebra

variable {G N I W : Type} [Group G] [AddCommGroup N] [DistribMulAction G N]
  {K : Type} [Field K] [AddCommGroup W] [Module K W]

/-- Turn a group representation in endomorphisms into automorphisms. -/
def automorphisms (σ : Representation K (FreeGroup I) W) :
    FreeGroup I →* (W ≃ₗ[K] W) where
  toFun g := LinearEquiv.ofBijective (σ g) (σ.apply_bijective g)
  map_one' := by
    apply LinearEquiv.ext
    intro x
    change σ 1 x = x
    rw [map_one]
    rfl
  map_mul' a b := by
    apply LinearEquiv.ext
    intro x
    change σ (a * b) x = σ a (σ b x)
    rw [map_mul]
    rfl

/-- Keep the orbit bound for the particular detecting representation.
The ambient action is only required to agree on H. -/
theorem representation_witness [Module K[FreeGroup I] N] (H : Subgroup G) [H.FiniteIndex]
    (e : H ≃* FreeGroup I)
    (compat : ∀ h : H, ∀ y : N, h.val • y = MonoidAlgebra.of K (FreeGroup I) (e h) • y)
    [FiniteDimensional K W] [Finite W] (σ : Representation K (FreeGroup I) W)
    (φ : N →ₗ[K[FreeGroup I]] σ.asModule) {x : N} (hx : φ x ≠ 0) :
    ∃ J : Subgroup G, J ≤ H ∧ J.FiniteIndex ∧ J.normalCore.FiniteIndex ∧
      J.index ≤ (Nat.card W - 1) * H.index ∧
      x ∉ differences J N ∧ x ∉ differences J.normalCore N := by
  let ρ := (automorphisms σ).comp e.toMonoidHom
  let q := σ.asModuleEquiv.toLinearMap.toAddMonoidHom.comp φ.toAddMonoidHom
  have eq (h : H) (y : N) : q (h.val • y) = ρ h (q y) := by
    change σ.asModuleEquiv (φ (h.val • y)) = σ (e h) (σ.asModuleEquiv (φ y))
    rw [compat, map_smul, Representation.asModuleEquiv_map_smul,
      Representation.asAlgebraHom_of]
  have nonzero : q x ≠ 0 := fun hz => hx (σ.asModuleEquiv.injective (hz.trans (map_zero _).symm))
  obtain ⟨J, le, fin, bound, live, core⟩ := witness H ρ q eq nonzero
  exact ⟨J, le, fin, J.finiteIndex_normalCore, bound, live, core⟩

/-- Each specified nonzero element survives on a finite-index subgroup
of G inside H and on its finite-index normal core in G. -/
theorem field_witness (K : Type) [Field K] [Finite K] [Module K[FreeGroup I] N]
    [Module.FinitePresentation K[FreeGroup I] N]
    (H : Subgroup G) [H.FiniteIndex] (e : H ≃* FreeGroup I)
    (compat : ∀ h : H, ∀ y : N, h.val • y = MonoidAlgebra.of K (FreeGroup I) (e h) • y)
    {x : N} (hx : x ≠ 0) :
    ∃ J : Subgroup G, J ≤ H ∧ J.FiniteIndex ∧ J.normalCore.FiniteIndex ∧
      x ∉ differences J N ∧ x ∉ differences J.normalCore N := by
  obtain ⟨W, _, _, _, σ, φ, nonzero⟩ := Wall194.Compress.detect K I x hx
  have finite : Finite W := Module.finite_of_finite K
  obtain ⟨J, sub, fin, core, -, both⟩ := representation_witness H e compat σ φ nonzero
  exact ⟨J, sub, fin, core, both⟩

#print axioms automorphisms
#print axioms representation_witness
#print axioms field_witness

end WallFinite
