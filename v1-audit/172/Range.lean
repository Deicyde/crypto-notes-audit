import CircuitBounds.Seeded

namespace Audit172.Closing
open CircuitBounds ProofSystems

variable {n s : ℕ} {f : Input n → Bool}

def realizes (U : SeededCircuit n) (f : Input n → Bool) : Prop :=
  ∃ y : U.Var → Bool, ∀ Γ ∈ U.tau f, Γ y

/-- A description can be realized by a circuit with no free seeds. -/
theorem from_description (pos : 0 < s) (K : Description n s)
    (right : ∀ α g, K.RightAt f α g) :
    ∃ U : SeededCircuit n, U.size = s ∧ (∀ g, ¬ U.IsSeed g) ∧ realizes U f := by
  let U : SeededCircuit n :=
    ⟨s, K.toCircuit, fun _ => False, ⟨s-1, by omega⟩, by simp; omega, id⟩
  let y : U.Var → Bool := fun z => K.val z.1 z.2
  have values (α : Input n) : U.value f y α = K.val α := by
    funext g
    by_cases h : g = U.output
    · subst g
      exact (ite_eq_left rfl).trans ((right α U.output).2 U.output_last).symm
    · rw [SeededCircuit.value, ite_eq_right h]
      simp [y, SeededCircuit.var, U]
  refine ⟨U, rfl, fun _ => id, y, ?_⟩
  rintro _ ⟨α,g,rfl⟩ _
  rw [values]
  exact (right α g).1

theorem carried {V : Type} {Φ : CNF V} (enc : IsEncoding Φ s f)
    {U : SeededCircuit n} (fits : U.size ≤ s) (ok : realizes U f) : Φ.Satisfiable := by
  obtain ⟨ρ,reduces⟩ := enc U fits
  obtain ⟨y,all⟩ := ok
  refine ⟨ρ.values y, fun C mem => ?_⟩
  rcases reduces (Clause.Holds C) ⟨C,mem,rfl⟩ with free | ⟨Γ,h,step⟩
  · exact free y
  · exact step y (all Γ h)

/-- Exact envelope. No individual lift has to attain this whole set. -/
theorem envelope (pos : 0 < s) :
    (circuitFormula s f).Satisfiable ↔
      ∃ U : SeededCircuit n, U.size ≤ s ∧ realizes U f := by
  constructor
  · intro h
    obtain ⟨K,right⟩ := description_of_satisfiable (α := id) (s := s) (f := f) h
    obtain ⟨U,size,_,ok⟩ := from_description pos K right
    exact ⟨U,size.le,ok⟩
  · rintro ⟨U,fits,ok⟩
    exact carried (circuitFormula_isEncoding s f) fits ok

theorem all_encodings (pos : 0 < s) :
    (circuitFormula s f).Satisfiable ↔
      ∀ {V : Type} (Φ : CNF V), IsEncoding Φ s f → Φ.Satisfiable := by
  constructor
  · intro h V Φ enc
    obtain ⟨U,fits,ok⟩ := (envelope pos).mp h
    exact carried enc fits ok
  · exact fun h => h _ (circuitFormula_isEncoding s f)

#print axioms from_description
#print axioms carried
#print axioms envelope
#print axioms all_encodings
end Audit172.Closing
