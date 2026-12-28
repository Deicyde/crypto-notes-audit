import TractableCSP.LichterPago.Tseitin
import Condition

/- Adapted under CC0 1.0 from anthropics/crypto-notes, note 141,
   Examples.lean 105–123. The witness is chosen before any coefficient ring.
   There is no upper bound on the other primes tested. -/

noncomputable section
namespace TractableCSP.Audit141
open Finset LichterPago

/-- One unsolvable instance at level k passes the joint fixing and pruning
    process over all commutative coefficient rings in which p is a unit.
    It also passes when testing all other primes, or those up to any bound. -/
theorem one_instance {p : ℕ} [Fact p.Prime] (k : ℕ) :
    ∃ (n : ℕ) (I : Instance (allEquations p) (Fin n)),
      ¬ HasSolution I ∧ UnitAccepts p k I ∧ OtherPrimesAccept p k I ∧ ∀ d : ℕ, OmitAccepts p k d I := by
  obtain ⟨n, X, unsolvable, L, denominator, numerator, solves⟩ := exists_deceptive_system p (2 * k)
  let I : Instance (allEquations p) (Fin n) := X.map fun e => ⟨Fintype.equivFin _ e.1, e.2⟩
  have holds (s : Fin n → ZMod p) (U : Finset (Fin n)) :
      (∀ c ∈ I, (∀ j, c.2 j ∈ U) → (fun j => s (c.2 j)) ∈ (allEquations p).rel c.1) ↔
        ∀ e ∈ X, (∀ j, e.2 j ∈ U) → Holds e.1 fun j => s (e.2 j) := by
    simp only [I, List.forall_mem_map, Set.mem_ofPred_eq, Equiv.symm_apply_apply]
  have accepted : UnitAccepts p k I := by
    refine (unit_iff p k I).2 ⟨{y ∈ L.support | #(vars y) ≤ k}, fun y mem => ⟨mem.2, ?_⟩, ?_, ?_⟩
    · exact (L.support_subset (I := I) (fun U size i => (holds _ U).2 (solves U size i)) mem.1).2
    · have : Nonempty L.Row := Fintype.card_pos_iff.1 (Nat.pos_of_dvd_of_pos denominator
        (pow_pos (Fact.out : p.Prime).pos n))
      exact ⟨fun _ => none, ⟨by simp [vars], Classical.arbitrary _, by simp [Contains]⟩, by simp [vars]⟩
    · intro z hz Λ _ unit
      refine condition_any L hz.2 (isUnit_of_dvd_unit
        (map_dvd (Int.castRingHom Λ) (numerator z hz.1)) ?_)
      simpa using unit.pow n
  exact ⟨n, I, fun ⟨s, solution⟩ => unsolvable
    ⟨s, fun e mem => (holds s univ).1 (fun c hc _ => solution c hc) e mem (by simp)⟩,
    accepted, all_other_tests Fact.out accepted⟩

#print axioms one_instance

end TractableCSP.Audit141
