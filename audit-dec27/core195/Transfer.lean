import Boolean
import Patterns

/-! The normal core of a sparse lift can be required to enter an arbitrary
prescribed finite quotient with a faithful upper unitriangular representation. -/
namespace Core195
open FreeGroup
variable {I Q P R : Type} [Group Q] [DecidableEq Q] [Group P] [Ring R]
  {r : ℕ} (π : FreeGroup I →* Q) (ρ : FreeGroup I →* P)

omit [Group Q] in
theorem selected_append (u v : List (Q × P)) (T : Finset Q) :
    selected (u ++ v) T = selected u T * selected v T := by
  induction u with
  | nil => simp [selected]
  | cons b u ih => obtain ⟨x,a⟩ := b; simp [selected,ih,mul_assoc]

/-- The same colored word works for every set of colors. -/
theorem recording [Fintype Q] (w : FreeGroup I) (x : Q) :
    ∃ u : List (Q × P), selected u Finset.univ = ρ w ∧
      ∀ T, selected u T = Patterns.selected π ρ T w x := by
  induction w using FreeGroup.induction_on generalizing x with
  | one => exact ⟨[],by simp [selected],by simp [Patterns.selected,selected,right]⟩
  | of i =>
    refine ⟨[(x,ρ (of i))],by simp [selected],?_⟩
    intro T
    simp [selected, Patterns.selected, Patterns.forward, Patterns.weight]
  | inv_of i _ =>
    refine ⟨[(x*(π (of i))⁻¹, (ρ (of i))⁻¹)],by simp [selected],?_⟩
    intro T
    by_cases h : x*(π (of i))⁻¹ ∈ T <;>
      simp [selected, Patterns.selected, Patterns.backward, Patterns.weight,h]
  | mul g h hg hh =>
    obtain ⟨u,hu,eu⟩ := hg x
    obtain ⟨v,hv,ev⟩ := hh (x*π g)
    exact ⟨u ++ v,by rw [selected_append,hu,hv,_root_.map_mul],fun T => by
      rw [selected_append,eu,ev,Patterns.selected_mul]⟩

/-- Including any extra base-sheet coordinate amounts to restricting the
stabilizer, so the conclusion still holds for every such subgroup V. -/
theorem force [Fintype Q] (onto : Function.Surjective π)
    (σ : P →* Mat r R) (faithful : Function.Injective σ)
    (tri : ∀ a i k, k ≤ i → (σ a - 1) i k = 0)
    (S : Finset Q) (rich : Patterns.covers S (r-1))
    (c : Finset Q → P) (V : Subgroup (FreeGroup I))
    (sub : V ≤ fix (Patterns.action π ρ S) (1,c)) :
    V.normalCore ≤ ρ.ker := by
  intro w hw
  have hc : w ∈ (fix (Patterns.action π ρ S) (1,c)).normalCore := fun x => sub (hw x)
  obtain ⟨u,hu,eu⟩ := recording π ρ w 1
  change ρ w = 1
  rw [← hu]
  apply recover_product σ tri faithful u
  intro s hs
  exact (eu s).trans (Patterns.core π ρ S onto (r-1) rich w c hc s (by omega))

#print axioms selected_append
#print axioms recording
#print axioms force
end Core195
