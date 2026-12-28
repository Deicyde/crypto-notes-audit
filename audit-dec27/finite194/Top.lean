import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Pi

/- Vanishing of the top cohomology of a length-three chain complex means
every map on its last chain module extends along the last boundary. -/
namespace WallAudit.Top
variable {R P Q : Type*} [Ring R] [AddCommGroup P] [Module R P]
  [AddCommGroup Q] [Module R Q]

def Extends (d : P →ₗ[R] Q) (M : Type*) [AddCommGroup M] [Module R M] : Prop :=
  ∀ f : P →ₗ[R] M, ∃ g : Q →ₗ[R] M, ∀ x, g (d x) = f x

theorem product {d : P →ₗ[R] Q} {I : Type*} {V : I → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    (h : ∀ i, Extends d (V i)) : Extends d (∀ i, V i) := by
  intro f
  choose g hg using fun i => h i ((LinearMap.proj i).comp f)
  exact ⟨LinearMap.pi g, fun x => funext (fun i => hg i x)⟩

theorem quotient [Module.Projective R P] {d : P →ₗ[R] Q} {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (h : Extends d M) (e : M →ₗ[R] N) (he : Function.Surjective e) :
    Extends d N := by
  intro f
  obtain ⟨v, hv⟩ := Module.projective_lifting_property e f he
  obtain ⟨g, hg⟩ := h v
  refine ⟨e.comp g, fun x => ?_⟩
  rw [LinearMap.comp_apply, hg, ← LinearMap.comp_apply, hv]

theorem coordinate_test {I : Type*} {d : (I → R) →ₗ[R] Q}
    (h : Extends d R) : ∃ r : Q →ₗ[R] (I → R), Function.LeftInverse r d := by
  exact product (V := fun _ : I => R) (fun _ => h) LinearMap.id

theorem consequences {d : P →ₗ[R] Q} (h : ∃ r : Q →ₗ[R] P, Function.LeftInverse r d)
    (M : Type*) [AddCommGroup M] [Module R M] : Function.Injective d ∧ Extends d M := by
  obtain ⟨r, hr⟩ := h
  exact ⟨hr.injective, fun f => ⟨f.comp r, fun x => congrArg f (hr x)⟩⟩

#print axioms product
#print axioms quotient
#print axioms coordinate_test
#print axioms consequences
end WallAudit.Top
