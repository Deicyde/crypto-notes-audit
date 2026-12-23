import Shared.ProofSystems.Frege

/- These lemmas apply to the shared implementation used in Note 171.
   The underlying signed literal set of each row must have a match.
   No assumptions on row order, multiplicity, width or system completeness. -/
namespace OrderAudit
open ProofSystems ProofSystems.Frege
variable {V : Type} {Φ Ψ : CNF V} {C D : Clause V}

def Covers (Φ Ψ : CNF V) : Prop :=
  ∀ C ∈ Φ, ∃ D ∈ Ψ, ∀ l, l ∈ C ↔ l ∈ D

theorem same_clause (h : ∀ l, l ∈ C ↔ l ∈ D) (A : Formula V) :
    A.IsClause C ↔ A.IsClause D := by
  have empty : C = [] ↔ D = [] := by
    cases C with
    | nil =>
      cases D with
      | nil => exact Iff.rfl
      | cons l _ => exact False.elim (List.not_mem_nil ((h l).mpr List.mem_cons_self))
    | cons l _ =>
      cases D with
      | nil => exact False.elim (List.not_mem_nil ((h l).mp List.mem_cons_self))
      | cons _ _ => simp
  simp only [Formula.IsClause, empty, List.mem_map, h]

theorem hypotheses (h : Covers Φ Ψ) (A : Formula V) :
    (∃ C ∈ Φ, A.IsClause C) → (∃ D ∈ Ψ, A.IsClause D) := by
  rintro ⟨C, mem, valid⟩
  obtain ⟨D, memD, matchD⟩ := h C mem
  exact ⟨D, memD, (same_clause matchD A).mp valid⟩

theorem refutation_iff (h : Covers Φ Ψ) (g : Covers Ψ Φ)
    (F : System) (lines : List (Formula V)) :
    F.Refutation Φ lines ↔ F.Refutation Ψ lines := by
  have hyp : (fun A : Formula V => ∃ C ∈ Φ, A.IsClause C) =
      (fun A : Formula V => ∃ D ∈ Ψ, A.IsClause D) :=
    funext fun A => propext ⟨hypotheses h A, hypotheses g A⟩
  unfold System.Refutation
  rw [hyp]

theorem holds (h : Covers Φ Ψ) (x : V → Bool) : Ψ.Holds x → Φ.Holds x := by
  intro valid C mem
  obtain ⟨D, memD, matchD⟩ := h C mem
  obtain ⟨l, hl, lit⟩ := valid D memD
  exact ⟨l, (matchD l).mpr hl, lit⟩

theorem satisfiable_iff (h : Covers Φ Ψ) (g : Covers Ψ Φ) :
    Φ.Satisfiable ↔ Ψ.Satisfiable := by
  exact ⟨fun ⟨x, p⟩ => ⟨x, holds g x p⟩, fun ⟨x, p⟩ => ⟨x, holds h x p⟩⟩

#print axioms refutation_iff
#print axioms satisfiable_iff
end OrderAudit
