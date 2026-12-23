import Std

/-!
The exact finite-index guard from note 156, Definitions/QMA.lean line 17.
Support is arbitrary because the proof does not depend on state amplitudes.
-/
namespace WitnessWidth

def blank {n : Nat} (m : Nat) (support : (Fin n → Bool) → Prop) : Prop :=
  ∀ z, support z → ∀ i : Fin n, m ≤ i → z i = false

theorem clipped {n : Nat} (m : Nat) (support : (Fin n → Bool) → Prop) :
    blank m support ↔ blank (min m n) support := by
  unfold blank
  constructor
  · intro h z hz i hi
    exact h z hz i (by omega)
  · intro h z hz i hi
    exact h z hz i (by omega)

theorem oversized {n m : Nat} (h : n ≤ m) (support : (Fin n → Bool) → Prop) :
    blank m support := by
  intro z hz i hi
  omega

theorem one_qubit :
    let support := fun z : Fin 1 → Bool => z 0 = true
    ¬blank 0 support ∧ blank 1 support ∧ blank 1000 support := by
  refine ⟨?_, oversized (by decide) _, oversized (by decide) _⟩
  intro h
  cases h (fun _ => true) rfl 0 (by decide)

#print axioms clipped
#print axioms oversized
#print axioms one_qubit
end WitnessWidth
