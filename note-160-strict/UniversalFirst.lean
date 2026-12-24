import Scope
noncomputable section
namespace SizeDepth.Strict
open Complexity ProofSystems Reduction Original

/-- The closed width-two sentence ∀x ∃y. x ∨ y. -/
def universalFirst : QuantifiedFormula :=
  ([(true,⟨0⟩), (false,⟨1⟩)], [[(⟨0⟩,true), (⟨1⟩,true)]])

theorem universal_first_check :
    let x := encode universalFirst
    universalFirst.IsClosed ∧ (∀ C ∈ universalFirst.2, C.length ≤ 3) ∧
    AlternatingInput x ∧ ¬ Restricted x ∧ x ∈ QBF ∧ x ∈ flipped := by
  have hc : universalFirst.IsClosed := by
    simp [QuantifiedFormula.IsClosed, universalFirst, List.forall_mem_cons]
  have ha : AlternatingInput (encode universalFirst) :=
    ⟨universalFirst, by
      simp [universalFirst, List.isChain_cons_cons, List.isChain_cons], rfl⟩
  have hy : encode universalFirst ∈ QBF := by
    refine ⟨universalFirst, ⟨hc, ?_⟩, rfl⟩
    simp only [universalFirst, QuantifiedFormula.Holds]
    intro b
    refine ⟨true, ?_⟩
    simp [CNF.Holds, Clause.Holds, List.forall_mem_cons, or_and_right, exists_or]
  refine ⟨hc, by simp [universalFirst], ha, ?_, hy, (correct_on_alternating _ ha).mpr hy⟩
  rintro ⟨Φ, _, _, ⟨v, q, hq⟩, _, eq⟩
  obtain rfl := encode_injective eq
  simp [universalFirst] at hq

#print axioms universal_first_check
end SizeDepth.Strict
