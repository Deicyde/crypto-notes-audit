import Locality
import FregeModP.LowerBounds.Pigeons
import FregeModP.OtherModuli.Partitions
import FregeModP.OtherModuli.Tseitin

/-! Direct applications with the board, symbols and formulas of Note 170. -/
noncomputable section
namespace FregeModP.Audit
open ProofSystems
variable {p q m n M N k : ℕ}

theorem pigeons (h : M ≤ m) : (board p m n).Interprets 1 (FPHP M n) :=
  (locallyTrue_FPHP h).exactInterprets

theorem onto (m n : ℕ) : (board p m n).Interprets 1 (ontoFPHP m n) :=
  (locallyTrue_ontoFPHP m n).exactInterprets

theorem counts (hq : 1 ≤ q) (total : m + n * (q - 1) + k * q = N) :
    (board p m n).Interprets 1 (Count q N) := by
  obtain ⟨_, h⟩ := locallyTrue_count (m := m) (n := n) (k := k) hq total
  exact h.exactInterprets

variable {V E : Type} [Fintype V] [Fintype E] {G : Multigraph V E}

/-- The charge is explicit here because the board must have its prescribed surplus. -/
theorem flows (connected : G.toSimpleGraph.Connected) (minor : IsMinor (grid N) G.toSimpleGraph)
    (hm : m ≤ N) (hn : n ≤ N) {charge : V → ZMod q}
    (surplus : (m - n : ZMod q) = ∑ z, charge z) {X : Type} {Φ : CNF X}
    (edge : X → E) (code : X → ZMod q → Bool)
    (states : ∀ C ∈ Φ, ∃ z, (∀ l ∈ C, z ∈ G.ends (edge l.1)) ∧
      ∀ y, outflow G y z = charge z → C.Holds fun a => code a (y (edge a))) :
    (board p m n).Interprets 2 Φ := by
  obtain ⟨_, h⟩ := exists_meetsLocally connected minor hm hn surplus
  exact (h.locallyTrue edge code states).exactInterprets

theorem parity [DecidableEq E] (connected : G.toSimpleGraph.Connected) (minor : IsMinor (grid N) G.toSimpleGraph)
    (hm : m ≤ N) (hn : n ≤ N) {charge : V → ZMod 2}
    (surplus : (m - n : ZMod 2) = ∑ z, charge z) :
    (board p m n).Interprets 2 (Tseitin.formula G charge) :=
  flows connected minor hm hn surplus id (fun _ f => f = 1) (fun _ => parity_clauses)

#print axioms pigeons
#print axioms onto
#print axioms counts
#print axioms flows
#print axioms parity
end FregeModP.Audit
