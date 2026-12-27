import SubgroupMembership.Statements
import SubgroupMembership.Background.Problems

/-! Test the two readings of subgroup membership in note 190. Require a
finite generating system to exist even in the all-generators formulation. -/

namespace SubgroupMembership.Audit
open ComputablePred (computable_of_manyOneReducible)

variable {G : Type} [Group G]

def HasGenerators (G : Type) [Group G] : Prop :=
  ∃ n : ℕ, Nonempty (Group.Generators G (Fin n))

def FixedSubgroup (G : Type) [Group G] : Prop :=
  HasGenerators G ∧ ∃ H : Subgroup G, H.FG ∧ ∀ (n : ℕ) (y : Group.Generators G (Fin n)),
    ¬ ComputablePred (MembershipProblem y.val (H : Set G))

theorem fixed_iff : HasUndecidableSubgroup G ↔ FixedSubgroup G := by
  constructor
  · rintro ⟨H,fg,m,x,hx⟩
    exact ⟨⟨m,⟨x⟩⟩,H,fg,fun _ y hy =>
      hx (computable_of_manyOneReducible (membershipProblem_reduces x.val y (H : Set G)) hy)⟩
  · rintro ⟨⟨m,⟨x⟩⟩,H,fg,all⟩
    exact ⟨H,fg,m,x,all m x⟩

theorem one_relator_iff : OneRelatorUndecidable ↔ FixedSubgroup E := fixed_iff

theorem cycles_iff : CyclesUndecidable ↔
    ∀ n ≥ 5, FixedSubgroup (ArtinGroup (SimpleGraph.cycleGraph n)) := by
  simp only [CyclesUndecidable,fixed_iff]

theorem braids_iff : BraidsUndecidable ↔
    FixedSubgroup (BraidGroup 4) ∧ FixedSubgroup (MulAut (F 2)) :=
  and_congr fixed_iff fixed_iff

theorem list_iff : HasDecidableSubgroupMembership G ↔
    HasGenerators G ∧ ∀ (n : ℕ) (y : Group.Generators G (Fin n)),
      ComputablePred (SubgroupMembershipProblem y.val) := by
  constructor
  · rintro ⟨m,x,hx⟩
    exact ⟨⟨m,⟨x⟩⟩,fun _ y =>
      computable_of_manyOneReducible (subgroupMembershipProblem_reduces y.val x) hx⟩
  · rintro ⟨⟨m,⟨x⟩⟩,all⟩
    exact ⟨m,x,all m x⟩

#print axioms fixed_iff
#print axioms one_relator_iff
#print axioms cycles_iff
#print axioms braids_iff
#print axioms list_iff

end SubgroupMembership.Audit

namespace SubgroupMembership.Audit
open FreeGroup (evalWord)

variable {G : Type} [Group G]

/-- A single ordered list of elements can be fixed before the alphabet.
Only the encodings of those elements need to depend on the generators. -/
def ConstantList (G : Type) [Group G] : Prop :=
  HasGenerators G ∧ ∃ L : List G, ∀ (n : ℕ) (y : Group.Generators G (Fin n)),
    ∃ l : List (Word n), l.map (evalWord y.val) = L ∧
      ¬ ComputablePred (fun w => SubgroupMembershipProblem y.val (w,l))

theorem list_fixed_iff : HasUndecidableSubgroup G ↔ ConstantList G := by
  classical
  constructor
  · intro h
    obtain ⟨gen, _, ⟨T,rfl⟩, hard⟩ := fixed_iff.mp h
    refine ⟨gen, T.toList, fun n y => ?_⟩
    choose code eq using exists_word y
    refine ⟨T.toList.map code, ?_, ?_⟩
    · simp [List.map_map, Function.comp_def, eq]
    · have image : evalWord y.val '' {w | w ∈ T.toList.map code} = (T : Set G) := by
        ext
        simp [eq]
      have same : (fun w => SubgroupMembershipProblem y.val (w,T.toList.map code)) =
          MembershipProblem y.val (Subgroup.closure (T : Set G) : Set G) := by
        funext w
        rw [SubgroupMembershipProblem, image]
        rfl
      rw [same]
      exact hard n y
  · rintro ⟨⟨n,⟨y⟩⟩, _, all⟩
    obtain ⟨l, _, hard⟩ := all n y
    have fin : {w | w ∈ l}.Finite := by simp
    exact ⟨_, fg_closure (fin.image (evalWord y.val)), n, y, hard⟩

#print axioms list_fixed_iff
end SubgroupMembership.Audit
