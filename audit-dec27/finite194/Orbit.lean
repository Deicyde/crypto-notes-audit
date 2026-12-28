import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Descent to a bounded finite cover. A nonzero equivariant image
over a finite-index subgroup gives a functional fixed on a finite
cover and on its normal core. -/
noncomputable section
namespace WallFinite
open Module MulAction

variable {G N K W : Type} [Group G] [AddCommGroup N] [DistribMulAction G N]
  [Field K] [AddCommGroup W] [Module K W]

/-- A class in the coinvariants is nonzero if some invariant additive
functional is nonzero on it. -/
def differences (J : Subgroup G) (N : Type) [AddCommGroup N] [DistribMulAction G N] :
    AddSubgroup N :=
  AddSubgroup.closure {z | ∃ (g : G), g ∈ J ∧ ∃ x : N, z = g • x - x}

theorem survives {J : Subgroup G} (f : N →+ K) (x : N) (nonzero : f x ≠ 0)
    (invariant : ∀ g ∈ J, ∀ y : N, f (g • y) = f y) :
    x ∉ differences J N := by
  have le : differences J N ≤ f.ker := by
    apply (AddSubgroup.closure_le _).mpr
    rintro z ⟨g,hg,y,rfl⟩
    show f (g • y - y) = 0
    rw [map_sub,invariant g hg,sub_self]
  exact fun hx => nonzero (le hx)

theorem core_survives {J : Subgroup G} {x : N} (hx : x ∉ differences J N) :
    x ∉ differences J.normalCore N := by
  refine fun h => hx (AddSubgroup.closure_mono ?_ h)
  rintro z ⟨g,hg,y,rfl⟩
  exact ⟨g,J.normalCore_le hg,y,rfl⟩

/-- Each nonzero functional is moved by precomposition with the inverse.
The zero functional will not be in this orbit. -/
@[instance_reducible] def dualAction {H : Type} [Group H] (ρ : H →* (W ≃ₗ[K] W)) :
    MulAction H (Module.Dual K W) where
  smul h l := l.comp (ρ h⁻¹).toLinearMap
  one_smul l := by
    change l.comp (ρ (1 : H)⁻¹).toLinearMap = l
    rw [inv_one,map_one]
    rfl
  mul_smul g h l := by
    change l.comp (ρ (g*h)⁻¹).toLinearMap =
      (l.comp (ρ h⁻¹).toLinearMap).comp (ρ g⁻¹).toLinearMap
    rw [mul_inv_rev,map_mul]
    rfl

theorem witness (H : Subgroup G) [H.FiniteIndex]
    [FiniteDimensional K W] [Finite W] (ρ : H →* (W ≃ₗ[K] W)) (q : N →+ W)
    (eq : ∀ h : H, ∀ y : N, q (h.val • y) = ρ h (q y))
    {x : N} (nonzero : q x ≠ 0) :
    ∃ J : Subgroup G, J ≤ H ∧ J.FiniteIndex ∧ J.index ≤ (Nat.card W - 1) * H.index ∧
      x ∉ differences J N ∧ x ∉ differences J.normalCore N := by
  classical
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one K nonzero
  let e := (Module.Basis.ofVectorSpace K W).toDualEquiv.toEquiv
  let _ : Finite (Module.Dual K W) := Finite.of_equiv W e
  let _ : MulAction H (Module.Dual K W) := dualAction ρ
  let L := stabilizer H l
  let J := L.map H.subtype
  have orbit_ne : (orbit H l).Nonempty := ⟨l,mem_orbit_self _⟩
  have bound : (orbit H l).ncard ≤ Nat.card W - 1 := by
    have sub : orbit H l ⊆ Set.univ \ ({0} : Set (Module.Dual K W)) := by
      rintro _ ⟨g,rfl⟩
      refine ⟨Set.mem_univ _,fun h => ?_⟩
      change l.comp (ρ g⁻¹).toLinearMap = 0 at h
      obtain ⟨u,hu⟩ := (ρ g⁻¹).surjective (q x)
      have bad := DFunLike.congr_fun h u
      change l (ρ g⁻¹ u) = 0 at bad
      rw [hu,hl] at bad
      exact one_ne_zero bad
    simpa only [Set.ncard_sdiff_singleton_of_mem (Set.mem_univ _),Set.ncard_univ,
      ← Nat.card_congr e] using Set.ncard_le_ncard sub
  have card : J.index = (orbit H l).ncard * H.index := by
    rw [show J = L.map H.subtype from rfl,Subgroup.index_map_subtype]
    exact congrArg (· * H.index) (index_stabilizer H l)
  have fin : J.FiniteIndex := by
    rw [Subgroup.finiteIndex_iff,card]
    exact mul_ne_zero (Set.ncard_pos (Set.toFinite _)|>.mpr orbit_ne).ne'
      (Subgroup.finiteIndex_iff.mp inferInstance)
  have live : x ∉ differences J N := by
    refine survives (l.toAddMonoidHom.comp q) x (show l (q x) ≠ 0 by rw [hl]; exact one_ne_zero) ?_
    rintro _ ⟨g,hg,rfl⟩ y
    have inv : g⁻¹ • l = l := L.inv_mem hg
    change l.comp (ρ (g⁻¹)⁻¹).toLinearMap = l at inv
    change l (q (g.val • y)) = l (q y)
    rw [eq]
    rw [inv_inv] at inv
    exact DFunLike.congr_fun inv (q y)
  exact ⟨J,by rintro _ ⟨g,_,rfl⟩; exact g.property,fin,card.trans_le
    (Nat.mul_le_mul_right _ bound),live,core_survives live⟩

#print axioms survives
#print axioms core_survives
#print axioms dualAction
#print axioms witness
end WallFinite
end
