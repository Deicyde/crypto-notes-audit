import Shared.ProofSystems.FregeComplete

/-!
Boundary test for the order of the quantifiers in Note 169.
The theorem under audit fixes the finite system before its eventual cutoff.
The new rule below depends on a chosen tautology A.
-/

namespace Note169
open ProofSystems ProofSystems.Frege

variable {F : System} {A : Formula Nat} {basis : List Connective}

def newAxiom (hA : A.Tautology) : Rule :=
  ⟨[], A, fun x _ => hA x⟩

theorem identity_substitution (A : Formula Nat) : A.subst Formula.var = A := by
  induction A <;> simp [Formula.subst, *]

theorem one_line (F : System) (hA : A.Tautology) :
    System.Proof (newAxiom hA :: F) A [A] ∧ proofSize [A] = A.size := by
  have step : System.Infers (newAxiom hA :: F) (fun _ => False) [] (A.subst Formula.var) :=
    .rule (r := newAxiom hA) Formula.var (.head _)
  rw [identity_substitution] at step
  exact ⟨⟨.cons .nil step (List.Subset.refl _), .head _⟩, by simp [proofSize]⟩

theorem keep_derivation (r : Rule) {H : Formula Nat → Prop} {lines : List (Formula Nat)}
    (d : Derivation (F.Infers H) lines) : Derivation (System.Infers (r :: F) H) lines := by
  induction d with
  | nil => exact .nil
  | cons _ step use ih =>
    refine .cons ih ?_ use
    cases step with
    | hypothesis h => exact .hypothesis h
    | rule σ mem => exact .rule σ (.tail _ mem)

theorem keep_completeness (hF : F.Complete basis) (hA : A.Tautology) (lang : A.Over basis) :
    System.Complete (newAxiom hA :: F) basis := by
  refine ⟨hF.not_mem, hF.or_mem, ?_, ?_⟩
  · intro r hr B hB
    rcases List.mem_cons.mp hr with rfl | old
    · have same : B = A := List.mem_singleton.mp hB
      exact same.symm ▸ lang
    · exact hF.rules_over r old B hB
  · intro Γ B inBasis entails
    obtain ⟨lines, d, mem, within⟩ := hF.derives Γ B inBasis entails
    exact ⟨lines, keep_derivation _ d, mem, within⟩

/-- For every supplied small tautology, a system of the same fixed rule
    count as all the others in this construction has a short proof. -/
theorem moving_system (hF : F.Complete basis) (hA : A.Tautology) (lang : A.Over basis)
    {n : Nat} (small : A.size ≤ n) :
    ∃ G : System, G.Complete basis ∧ G.length = F.length + 1 ∧
      G.Proof A [A] ∧ proofSize [A] ≤ n := by
  obtain ⟨proved, size⟩ := one_line F hA
  exact ⟨_, keep_completeness hF hA lang, rfl, proved, by rw [size]; exact small⟩

#print axioms one_line
#print axioms keep_completeness
#print axioms moving_system

/-- Exact integer checks on the final blockwise exponent comparison.
    Multiply the exponents by 1000 to clear the denominators. -/
theorem conversion_arithmetic :
    14 * 1840 + 1 = 25761 ∧
    2017 * 25761 = 51959937 ∧
    28250 * 1840 - 20000 = 51960000 ∧
    63 * 824760 < 51959937 ∧ 51959937 ≤ 63 * 824761 ∧
    25761 * 824761 = 21246668121 := by decide

#print axioms conversion_arithmetic

end Note169
