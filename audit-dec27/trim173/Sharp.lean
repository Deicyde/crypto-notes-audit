import Filter
import Count
import Gap

/- The optimal number of deletions is measured on distinct ordered
triples. All injective numberings and arbitrary repetitions are allowed. -/
namespace Trim173.Sharp
open ProofSystems DepthHierarchy

variable {d k n : ℕ} {F G : CNF ℕ}
  {a : (separating d k n).Var → ℕ} {b : (paper d k n).Var → ℕ}

noncomputable def surplus (d k n : ℕ) :=
  Nat.card (separating d k n).Clause - Nat.card (paper d k n).Clause

theorem positive (d k n : ℕ) (hk : 1 ≤ k) (hn : 2 ≤ n) : 0 < surplus (d+1) k n :=
  Nat.sub_pos_of_lt (Gap.strict d k n hk hn)

theorem best (hk : 1 ≤ k) (hf : (separating d k n).Renamed a F) :
    IsLeast {c : ℕ | ∃ (b : (paper d k n).Var → ℕ) (G : CNF ℕ),
      (paper d k n).Renamed b G ∧ (F.toFinset \ G.toFinset).card = c} (surplus d k n) := by
  let r := Retract.actual d k n
  constructor
  · have hg := Filtered.renamed r hf
    have sub : (Filtered.select r a F).toFinset ⊆ F.toFinset :=
      fun _ m => List.mem_toFinset.mpr ((Filtered.sublist r a F).subset (List.mem_toFinset.mp m))
    refine ⟨_,_,hg,?_⟩
    rw [Finset.card_sdiff_of_subset sub, Count.exact_count (Gap.full_unique d k n hk) hf,
      Count.exact_count (Gap.paper_unique d k n hk) hg]
    rfl
  · rintro _ ⟨b,G,hg,rfl⟩
    unfold surplus
    rw [← Count.exact_count (Gap.full_unique d k n hk) hf,
      ← Count.exact_count (Gap.paper_unique d k n hk) hg]
    exact Finset.le_card_sdiff _ _

theorem no_shared_list (d k n : ℕ) (hk : 1 ≤ k) (hn : 2 ≤ n)
    {a : (separating (d+1) k n).Var → ℕ} {b : (paper (d+1) k n).Var → ℕ}
    (hf : (separating (d+1) k n).Renamed a F) (hg : (paper (d+1) k n).Renamed b G) :
    ∃ C ∈ F, C ∉ G := by
  have le := (best hk hf).2 (show (F.toFinset \ G.toFinset).card ∈
    {c : ℕ | ∃ (b : (paper (d+1) k n).Var → ℕ) (G : CNF ℕ),
      (paper (d+1) k n).Renamed b G ∧ (F.toFinset \ G.toFinset).card = c} from ⟨b,G,hg,rfl⟩)
  obtain ⟨C,h⟩ := Finset.card_pos.mp ((positive d k n hk hn).trans_le le)
  exact ⟨C,List.mem_toFinset.mp (Finset.mem_sdiff.mp h).1,
    fun e => (Finset.mem_sdiff.mp h).2 (List.mem_toFinset.mpr e)⟩

theorem sizes (d k n : ℕ) (hk : 1 ≤ k) {a : (separating d k n).Var → ℕ}
    {b : (paper d k n).Var → ℕ} (ha : Function.Injective a) (hb : Function.Injective b)
    (s : ℕ) :
    ((∃ X, (separating d k n).Renamed a X ∧ X.size = s) ↔
      ∃ r : ℕ, s = (Nat.card (separating d k n).Clause + r) * 3) ∧
    ((∃ X, (paper d k n).Renamed b X ∧ X.size = s) ↔
      ∃ r : ℕ, s = (Nat.card (paper d k n).Clause + r) * 3) := by
  let i : Fin k := ⟨0,hk⟩
  let z : Fin (Lift.rows k (2^14*k)) := ⟨0,Nat.succ_pos _⟩
  exact ⟨Count.sizes (Gap.full_unique d k n hk) ha (Lift.Clause.root z i) s,
    Count.sizes (Gap.paper_unique d k n hk) hb (Lift.Clause.root z i) s⟩

#print axioms positive
#print axioms best
#print axioms no_shared_list
#print axioms sizes
end Trim173.Sharp
