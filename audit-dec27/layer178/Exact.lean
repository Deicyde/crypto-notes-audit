import LayerTest
import Small

noncomputable section
namespace GraphIsomorphism.Degree.Audit
open Equiv Finset PermGroups Pointwise Relation

variable {V : Type} [Fintype V] [DecidableEq V]
  {X Y : V → V → Bool} {v v' : V} {d : ℕ} {D : Finset V}
  {g h : Perm V} {H : Subgroup (Perm V)}

def cutoff (d : ℕ) := if d = 3 then 4 else d

theorem symmetric {U : Type} [Fintype U] [DecidableEq U] (pos : 2 ≤ d) :
    InGamma d (Perm U) ↔ Fintype.card U ≤ cutoff d := by
  rcases (show d = 2 ∨ d = 3 ∨ 4 ≤ d by omega) with e|e|ge
  · subst d
    exact two
  · subst d
    exact three
  · rw [cutoff,ite_eq_right (show d ≠ 3 by omega)]
    exact large_degree ge

/-- The complete cutoff for the next Layer at the *old* d. -/
theorem exact_step (L : Layer X Y v v' d D g H) (pos : 2 ≤ d)
    (mem : h ∈ (nextRows X Y v D g H).solution) :
    Layer X Y v v' d (reached X v D) (g * h) (groupOf (nextRows X Y v D g H).solution) ↔
    ∀ b ∈ reached X v (reached X v D), b ∉ reached X v D →
      (twins X (reached X v D) b).card ≤ cutoff d := by
  simp only [step L (by omega : 1 ≤ d) mem,symmetric pos,Fintype.card_coe]

/-- Recover the original claim, without an upper bound on target degrees. -/
theorem recover (L : Layer X Y v v' d D g H) (pos : 2 ≤ d)
    (degree : ∀ a, #{b | X a b = true} ≤ d)
    (mem : h ∈ (nextRows X Y v D g H).solution) :
    Layer X Y v v' d (reached X v D) (g * h) (groupOf (nextRows X Y v D g H).solution) := by
  apply (exact_step L pos mem).mpr
  intro b hb prev
  obtain eq|old|⟨a,ha,edge⟩ := mem_reached.mp hb
  · exact (prev (mem_reached.mpr (.inl eq))).elim
  · exact (prev old).elim
  have lim : d ≤ cutoff d := by unfold cutoff; split <;> omega
  refine (card_le_card ?_).trans ((degree a).trans lim)
  intro q hq
  exact (mem_filter_univ _).mpr (((mem_twins.mp hq).2 a ha).trans edge)

#print axioms symmetric
#print axioms exact_step
#print axioms recover
end GraphIsomorphism.Degree.Audit
