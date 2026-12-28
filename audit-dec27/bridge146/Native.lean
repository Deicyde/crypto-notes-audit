import Packed
import ThresholdCircuits.Definitions

/- Instantiation at the upstream predicates, including both preprocessing bits
   and the original convention for total gates and levels. -/
namespace Bridge146
open ThresholdCircuits Flags146

theorem equality (x y : Bits 6) : innerProduct x y = dot (pack x) (pack y) := by
  have bit (b : Bool) : (if b = true then (1 : ℕ) else 0) = b.toNat := by cases b <;> rfl
  have six (f : Fin 6 → ℕ) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
    simp [Fin.sum_univ_succ, Nat.add_assoc]
  rw [dot_eq]
  simp only [innerProduct, Finset.card_filter, bit, six]
  exact xor_six _ _ _ _ _ _

theorem six_bit_bound : HasCircuitAfterPreprocessing (@innerProduct 6) 51 2 := by
  obtain ⟨a,b,g,hg,ev⟩ := packed_circuit
  exact ⟨a,b,g,hg,fun x y => (equality x y).trans (ev x y)⟩

theorem rectangles {n : ℕ} {α : Type} [Inhabited α] (rect : List α)
    (A B : α → Bits n → Bool)
    (spec : ∀ x y, (∃ r ∈ rect, A r x = true ∧ B r y = true) ↔ innerProduct x y = false) :
    HasCircuitAfterPreprocessing (@innerProduct n) (rect.length + 1) 2 :=
  from_list innerProduct rect A B spec

#print axioms equality
#print axioms six_bit_bound
#print axioms rectangles
end Bridge146
