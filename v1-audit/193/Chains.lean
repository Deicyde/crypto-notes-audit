import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/- The cost of a single allowed step is its distance after folding to the model
   triangle. No assumption that a shortest chain is attained is needed. -/
namespace Intrinsic
variable {V : Type} (R : V → V → Prop) (cost : V → V → ℝ)

inductive Walk (s : V) : V → ℝ → Prop where
  | start : Walk s s 0
  | step {u v : V} {d : ℝ} : Walk s u d → R u v → Walk s v (d + cost u v)

def short (f : V → ℝ) : Prop := ∀ x y, R x y → f y - f x ≤ cost x y

def rises (s t : V) : Set ℝ := {a | ∃ f, short R cost f ∧ f t - f s = a}

noncomputable def length (s t : V) : ℝ := sInf {d | Walk R cost s t d}

variable {R cost}

theorem telescope {f : V → ℝ} (hf : short R cost f) {s t : V} {d : ℝ}
    (h : Walk R cost s t d) : f t - f s ≤ d := by
  induction h with
  | start => simp
  | @step u v d _ h ih => linarith [hf u v h]

variable (nonneg : ∀ x y, R x y → 0 ≤ cost x y)
    (connected : ∀ x y, ∃ d, Walk R cost x y d)

include nonneg in
theorem lower (s t : V) : 0 ∈ lowerBounds {d | Walk R cost s t d} := by
  intro d hd
  change Walk R cost s t d at hd
  induction hd with
  | start => exact le_rfl
  | step _ h ih => exact add_nonneg ih (nonneg _ _ h)

include nonneg connected in
theorem potential (s : V) : short R cost (length R cost s) := by
  intro x y h
  have bound : length R cost s y - cost x y ≤ length R cost s x := by
    refine le_csInf (connected s x) ?_
    intro d hd
    apply sub_le_iff_le_add.mpr
    exact csInf_le ⟨0, lower nonneg s y⟩ (Walk.step hd h)
  linarith

include nonneg connected in
theorem duality (s t : V) : sSup (rises R cost s t) = length R cost s t := by
  have zero : length R cost s s = 0 :=
    le_antisymm (csInf_le ⟨0, lower nonneg s s⟩ Walk.start)
      (le_csInf (connected s s) (lower nonneg s s))
  have attained : length R cost s t ∈ rises R cost s t :=
    ⟨length R cost s, potential nonneg connected s, by rw [zero, sub_zero]⟩
  have bound : length R cost s t ∈ upperBounds (rises R cost s t) := by
    rintro _ ⟨f, hf, rfl⟩
    exact le_csInf (connected s t) fun _ h => telescope hf h
  exact le_antisymm (csSup_le ⟨_, attained⟩ bound) (le_csSup ⟨_, bound⟩ attained)

#print axioms telescope
#print axioms potential
#print axioms duality
end Intrinsic
