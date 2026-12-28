import Solver

/- One machine receiving only the original encoding. The exponent is
chosen before both the input and the parameter. -/
noncomputable section
namespace Audit178
open Complexity GraphIsomorphism Equiv PermGroups

theorem general_budget (n : ℕ) :
    n ^ Nat.log 2 (max 2 n) ≤ n ^ Nat.log 2 n := by
  by_cases hn : 2 ≤ n
  · rw [max_eq_right hn]
  · have h : n = 0 ∨ n = 1 := by omega
    rcases h with rfl | rfl <;> decide

theorem common (schreier : Schreier) (gns : GroheNeuenSchweitzer) :
    ∃ (M : TuringMachine) (C : ℕ), ∀ I : StringInput,
      described (describe I.toInstance.solution) = I.isomorphisms ∧
      M.Outputs (encode I) (encode (describe I.toInstance.solution))
        ((codeLength I + I.n ^ Nat.log 2 I.n + 1) ^ C) ∧
      ∀ d, 2 ≤ d → InGamma d (generated I.generators) →
        M.Outputs (encode I) (encode (describe I.toInstance.solution))
          ((codeLength I + I.n ^ Nat.log 2 d + 1) ^ C) := by
  obtain ⟨c, tame⟩ := gns.tame
  have up (I : StringInput) (D d : ℕ) (two : 2 ≤ D) (le : D ≤ d) (ok : enough c I D) :
      enough c I d := Tame.mono ok le_rfl le (by omega) le_rfl
  have top (I : StringInput) : enough c I (max 2 I.n) :=
    tame _ (le_max_left ..) _ (inGamma_of_degree_le (generated I.generators)
      (by rw [Nat.card_fin]; exact le_max_right ..)) _
  obtain ⟨M, C, runs⟩ := one_machine (n := StringInput.n) (good := enough c)
    (β := fun I => Description I.n) (f := fun I => describe I.toInstance.solution)
    (reply := request) size up top (computation schreier gns.cameron c)
  refine ⟨M,C,fun I => ⟨I.described_solution, ?_, fun d two gamma => ?_⟩⟩
  · exact (runs I _ (le_max_left ..) (top I)).mono
      (Nat.pow_le_pow_left (Nat.add_le_add (Nat.add_le_add le_rfl (general_budget I.n)) le_rfl) C)
  · exact runs I d two (tame d two _ gamma I.n)

#print axioms general_budget
#print axioms common
end Audit178
