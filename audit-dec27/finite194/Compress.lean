import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.RepresentationTheory.Basic

/-!
Finite-dimensional detectors for finitely presented left modules over
the group algebra of a free group. No finiteness assumption on the
field or on the generating set of the group is needed.
-/
noncomputable section
namespace Wall194.Compress

open scoped MonoidAlgebra
open Finset

variable {K I V : Type} [Field K] [AddCommGroup V] [Module K V]
variable (ρ : Representation K (FreeGroup I) V)

/-- The generator acts as prescribed whenever both endpoints lie in W. -/
def Agrees (W : Submodule K V) (σ : Representation K (FreeGroup I) W) : Prop :=
  ∀ (i : I) (u : W), ρ (FreeGroup.of i) u ∈ W →
    (σ (FreeGroup.of i) u : V) = ρ (FreeGroup.of i) u

theorem extend_one (W : Submodule K V) [FiniteDimensional K W] (i : I) :
    ∃ g : W ≃ₗ[K] W, ∀ u : W, ρ (FreeGroup.of i) u ∈ W →
      (g u : V) = ρ (FreeGroup.of i) u := by
  let f := (ρ (FreeGroup.of i)).comp W.subtype
  let U := W.comap f
  let h : U →ₗ[K] W := (f.comp U.subtype).codRestrict W (fun x => x.property)
  have inj : Function.Injective h := by
    intro x y eq
    exact Subtype.ext (Subtype.ext ((ρ.apply_bijective _).injective (congrArg Subtype.val eq)))
  let e := LinearEquiv.ofInjective h inj
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq e
  refine ⟨g, fun u hu => ?_⟩
  exact congrArg W.subtype (hg ⟨u, hu⟩).symm

/-- The universal property of a free group imposes no additional equations on
the independent extensions of its generators. -/
theorem extend_all (W : Submodule K V) [FiniteDimensional K W] :
    ∃ σ : Representation K (FreeGroup I) W, Agrees ρ W σ := by
  choose g hg using extend_one ρ W
  let τ := FreeGroup.lift g
  let σ : Representation K (FreeGroup I) W :=
    { toFun := fun a => (τ a).toLinearMap
      map_one' := by rw [map_one]; rfl
      map_mul' := fun a b => by rw [map_mul]; rfl }
  refine ⟨σ, fun i u hu => ?_⟩
  change (FreeGroup.lift g (FreeGroup.of i) u : V) = _
  rw [FreeGroup.lift_apply_of]
  exact hg i u hu

/-- An arbitrary group word at x needs only finitely many intermediate
vectors. The inverse step uses the same extension backwards. -/
theorem word (a : FreeGroup I) (x : V) :
    ∃ T : Finset V, ∀ (W : Submodule K V) (σ : Representation K (FreeGroup I) W),
      Agrees ρ W σ → (∀ y ∈ T, y ∈ W) → ∀ u : W, (u : V) = x → (σ a u : V) = ρ a x := by
  classical
  induction a using FreeGroup.induction_on generalizing x with
  | one => exact ⟨∅, fun W σ _ _ u hu => by simpa using hu⟩
  | of i =>
    refine ⟨{ρ (FreeGroup.of i) x}, fun W σ agree mem u hu => ?_⟩
    subst x
    exact agree i u (mem _ (mem_singleton_self _))
  | inv_of i _ =>
    refine ⟨{ρ (FreeGroup.of i)⁻¹ x}, fun W σ agree mem u hu => ?_⟩
    let y : W := ⟨_, mem _ (mem_singleton_self _)⟩
    have sends : ρ (FreeGroup.of i) y = u := (ρ.self_inv_apply _ x).trans hu.symm
    have hit : σ (FreeGroup.of i) y = u :=
      Subtype.ext ((agree i y (sends ▸ u.property)).trans sends)
    rw [← hit, σ.inv_self_apply]
  | mul a b ha hb =>
    obtain ⟨Ta, left⟩ := ha (ρ b x)
    obtain ⟨Tb, right⟩ := hb x
    refine ⟨Ta ∪ Tb, fun W σ agree mem u hu => ?_⟩
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
    exact left W σ agree (fun y hy => mem y (mem_union_left _ hy)) _
      (right W σ agree (fun y hy => mem y (mem_union_right _ hy)) u hu)

/-- Additivity and scalar multiplication give the same finite control
for an entire coefficient in the group algebra. -/
theorem coefficient (a : K[FreeGroup I]) (x : V) :
    ∃ T : Finset V, ∀ (W : Submodule K V) (σ : Representation K (FreeGroup I) W),
      Agrees ρ W σ → (∀ y ∈ T, y ∈ W) → ∀ u : W, (u : V) = x →
        (σ.asAlgebraHom a u : V) = ρ.asAlgebraHom a x := by
  classical
  induction a using MonoidAlgebra.induction_linear with
  | zero => exact ⟨∅, fun W σ _ _ u _ => by simp⟩
  | add a b ha hb =>
    obtain ⟨Ta, left⟩ := ha
    obtain ⟨Tb, right⟩ := hb
    refine ⟨Ta ∪ Tb, fun W σ agree mem u hu => ?_⟩
    have la := left W σ agree (fun y hy => mem y (mem_union_left _ hy)) u hu
    have lb := right W σ agree (fun y hy => mem y (mem_union_right _ hy)) u hu
    simp only [map_add, LinearMap.add_apply, Submodule.coe_add, la, lb]
  | single g c =>
    obtain ⟨T, ht⟩ := word ρ g x
    refine ⟨T, fun W σ agree mem u hu => ?_⟩
    simp only [Representation.asAlgebraHom_single, LinearMap.smul_apply, Submodule.coe_smul_of_tower,
      ht W σ agree mem u hu]

section Rows
variable [Module K[FreeGroup I] V] {J : Type}
variable (acts : ∀ (a : K[FreeGroup I]) (x : V), ρ.asAlgebraHom a x = a • x)
include acts

/-- A row is the formal sum of finitely many group-ring multiples of the
generators. Its value in the new module agrees after inclusion into V. -/
theorem row (v : J → V) (z : J →₀ K[FreeGroup I]) :
    ∃ T : Finset V, ∀ (W : Submodule K V) (σ : Representation K (FreeGroup I) W),
      Agrees ρ W σ → (∀ y ∈ T, y ∈ W) → ∀ u : J → W, (∀ j, (u j : V) = v j) →
        (σ.asModuleEquiv (Finsupp.linearCombination K[FreeGroup I]
          (fun j => σ.asModuleEquiv.symm (u j)) z) : V) =
        Finsupp.linearCombination K[FreeGroup I] v z := by
  classical
  induction z using Finsupp.induction_linear with
  | zero => exact ⟨∅, fun W σ _ _ u _ => by simp⟩
  | add a b ha hb =>
    obtain ⟨Ta, left⟩ := ha
    obtain ⟨Tb, right⟩ := hb
    refine ⟨Ta ∪ Tb, fun W σ agree mem u hu => ?_⟩
    have la := left W σ agree (fun y hy => mem y (mem_union_left _ hy)) u hu
    have lb := right W σ agree (fun y hy => mem y (mem_union_right _ hy)) u hu
    simp only [map_add, Submodule.coe_add, la, lb]
  | single j a =>
    obtain ⟨T, ht⟩ := coefficient ρ a (v j)
    refine ⟨T, fun W σ agree mem u hu => ?_⟩
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply]
    exact (ht W σ agree mem (u j) (hu j)).trans (acts a (v j))

/-- One common span suffices for any finite set of rows. -/
theorem rows [Fintype J] (v : J → V) (E : Finset (J →₀ K[FreeGroup I])) :
    ∃ (W : Submodule K V) (_ : FiniteDimensional K W)
      (σ : Representation K (FreeGroup I) W)
      (g : (J →₀ K[FreeGroup I]) →ₗ[K[FreeGroup I]] σ.asModule),
      ∀ z ∈ E, (σ.asModuleEquiv (g z) : V) = Finsupp.linearCombination K[FreeGroup I] v z := by
  classical
  choose T ht using row ρ acts v
  let s := univ.image v ∪ E.biUnion T
  let W := Submodule.span K (s : Set V)
  have dim : FiniteDimensional K W := FiniteDimensional.span_of_finite K s.finite_toSet
  obtain ⟨σ, agree⟩ := extend_all ρ W
  let u (j : J) : W := ⟨v j, Submodule.subset_span
    (show v j ∈ s from mem_union_left _ (mem_image_of_mem _ (mem_univ _)))⟩
  refine ⟨W, dim, σ, Finsupp.linearCombination _ (fun j => σ.asModuleEquiv.symm (u j)), ?_⟩
  intro z hz
  exact ht z W σ agree (fun y hy => Submodule.subset_span
    (show y ∈ s from mem_union_right _ (mem_biUnion.mpr ⟨z, hz, hy⟩))) u (fun _ => rfl)

end Rows

/-- Factor the evaluation of the generators through the original module.
The inclusion of W into V recovers every requested vector, but that
inclusion is not required to intertwine the two group actions. -/
theorem finite_retraction (K I : Type) [Field K] {M : Type} [AddCommGroup M]
    [Module K M] [Module K[FreeGroup I] M] [IsScalarTower K K[FreeGroup I] M]
    [Module.FinitePresentation K[FreeGroup I] M] (B : Finset M) :
    ∃ (W : Submodule K M) (_ : FiniteDimensional K W)
      (σ : Representation K (FreeGroup I) W) (φ : M →ₗ[K[FreeGroup I]] σ.asModule),
      ∀ x ∈ B, (σ.asModuleEquiv (φ x) : M) = x := by
  classical
  let rep : Representation K (FreeGroup I) M := Representation.ofModule' M
  have acts (a : K[FreeGroup I]) (x : M) : rep.asAlgebraHom a x = a • x := by
    rw [Representation.asAlgebraHom_def]
    simp only [rep, Representation.ofModule', Equiv.apply_symm_apply]
    rfl
  obtain ⟨s, spans, t, kernel⟩ := Module.FinitePresentation.out (R := K[FreeGroup I]) (M := M)
  let f := Finsupp.linearCombination K[FreeGroup I] ((↑) : s → M)
  change Submodule.span K[FreeGroup I] (t : Set _) = LinearMap.ker f at kernel
  have onto : Function.Surjective f := by
    apply LinearMap.range_eq_top.mp
    simpa [f, Finsupp.range_linearCombination] using spans
  let lift (x : M) := (onto x).choose
  have hl (x : M) : f (lift x) = x := (onto x).choose_spec
  obtain ⟨W, dim, σ, g, values⟩ := rows rep acts ((↑) : s → M) (t ∪ B.image lift)
  have kill : LinearMap.ker f ≤ LinearMap.ker g := by
    rw [← kernel]
    refine Submodule.span_le.mpr fun z hz => ?_
    have rel : z ∈ LinearMap.ker f := by rw [← kernel]; exact Submodule.subset_span hz
    apply LinearMap.mem_ker.mpr
    apply σ.asModuleEquiv.injective
    rw [map_zero]
    exact Subtype.ext ((values z (mem_union_left _ hz)).trans (LinearMap.mem_ker.mp rel))
  let φ := ((LinearMap.ker f).liftQ g kill).comp (f.quotKerEquivOfSurjective onto).symm.toLinearMap
  have equation (z) : φ (f z) = g z := by simp [φ]
  refine ⟨W, dim, σ, φ, fun x hx => ?_⟩
  have eq : φ x = g (lift x) := (congrArg φ (hl x)).symm.trans (equation _)
  rw [eq]
  exact (values _ (mem_union_right _ (mem_image_of_mem _ hx))).trans (hl x)

/-- A specified nonzero element of an arbitrary finitely presented
left K[FreeGroup I]-module survives in a finite-dimensional representation. -/
theorem detect (K I : Type) [Field K] {M : Type} [AddCommGroup M]
    [Module K[FreeGroup I] M] [Module.FinitePresentation K[FreeGroup I] M]
    (x : M) (hx : x ≠ 0) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module K W) (_ : FiniteDimensional K W)
      (σ : Representation K (FreeGroup I) W) (φ : M →ₗ[K[FreeGroup I]] σ.asModule),
      φ x ≠ 0 := by
  let : Module K M := Module.compHom M (algebraMap K K[FreeGroup I])
  let : IsScalarTower K K[FreeGroup I] M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  obtain ⟨W, dim, σ, φ, h⟩ := finite_retraction K I ({x} : Finset M)
  refine ⟨W, inferInstance, inferInstance, dim, σ, φ, fun zero => ?_⟩
  have fixed := h x (mem_singleton_self x)
  rw [zero, map_zero] at fixed
  exact hx fixed.symm

/-- Over a finite field one can take the target module itself to be finite. -/
theorem finite_detect (K I : Type) [Field K] [Finite K] {M : Type} [AddCommGroup M]
    [Module K[FreeGroup I] M] [Module.FinitePresentation K[FreeGroup I] M]
    (x : M) (hx : x ≠ 0) :
    ∃ (U : Type) (_ : AddCommGroup U) (_ : Module K[FreeGroup I] U) (_ : Finite U)
      (φ : M →ₗ[K[FreeGroup I]] U), φ x ≠ 0 := by
  obtain ⟨W, _, _, _, σ, φ, nonzero⟩ := detect K I x hx
  have fin : Finite W := Module.finite_of_finite K
  exact ⟨σ.asModule, inferInstance, inferInstance,
    Finite.of_equiv W σ.asModuleEquiv.symm.toEquiv, φ, nonzero⟩

#print axioms extend_one
#print axioms extend_all
#print axioms word
#print axioms coefficient
#print axioms row
#print axioms rows
#print axioms finite_retraction
#print axioms detect
#print axioms finite_detect
end Wall194.Compress
