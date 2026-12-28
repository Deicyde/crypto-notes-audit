-- The restricted language rejects inputs outside the two restrictions.
namespace SizeDepth.Strict.Audit
open Complexity ProofSystems Shared

def restrictedLanguage : Lang := {x | PaperInputs x ∧ x ∈ QBF}

def twoExists : QuantifiedFormula :=
  ([(false,⟨0⟩), (false,⟨1⟩)], [[(⟨0⟩,true), (⟨1⟩,true)]])

theorem twoExists_check :
    twoExists.IsClosed ∧ (∀ C ∈ twoExists.2, C.length ≤ 3) ∧
    encode twoExists ∈ QBF ∧ encode twoExists ∉ restrictedLanguage := by
  have hc : twoExists.IsClosed := by
    simp [QuantifiedFormula.IsClosed, twoExists, List.forall_mem_cons]
  refine ⟨hc, by simp [twoExists], ?_, ?_⟩
  · refine ⟨twoExists, ⟨hc, ?_⟩, rfl⟩
    simp only [twoExists, QuantifiedFormula.Holds]
    refine ⟨false, true, ?_⟩
    simp [CNF.Holds, Clause.Holds, List.forall_mem_cons, or_and_right, exists_or]
  · rintro ⟨⟨Φ, _, _, chain, eq⟩, _⟩
    obtain rfl := encode_injective eq
    simp [twoExists, List.isChain_cons_cons] at chain

theorem upstream_premise_fails : ¬ AgreesWithQBF restrictedLanguage := by
  intro h
  obtain ⟨closed, _, yes, no⟩ := twoExists_check
  exact no ((h twoExists closed).mpr yes)

theorem restricted_lower_bound :
    ∀ ε : ℝ, 0 < ε → ε < 1 / 3 → restrictedLanguage ∉ DTIME (power (4 / 3 - ε)) := by
  intro ε pos small
  exact any_completion pos small 0 (fun _ hx _ => and_iff_right hx)

#print axioms twoExists_check
#print axioms upstream_premise_fails
#print axioms restricted_lower_bound

end SizeDepth.Strict.Audit
