import Maps
import DepthHierarchy.Formulas.Lift

/- Remove exactly the inner-table tags at the ends of chains.
All six native clause constructors keep their original index types. -/
namespace Trim173
open ProofSystems DepthHierarchy
open DepthHierarchy.Lift
variable {A : ThreeCNF} {q K : ℕ}

def inside : Table A q → Prop
  | .inner _ i => 0 < i.val ∧ i.val < q
  | _ => True

def keep : Var A q K → Prop
  | .color X _ _ => inside X
  | _ => True

theorem table_inside (ch : Chain A) (i : Fin (q+1)) : inside (ch.table i) := by
  unfold Chain.table
  split
  · cases ch <;> trivial
  · split
    · cases ch <;> trivial
    · simp only [inside]
      omega

theorem partner_keep (ch : Chain A) (i : Fin q) (b : Bool) (r s : Fin K) :
    keep (partner ch i b r s) := by
  cases b <;> trivial

theorem holds_keep (c : A.Clause) (j : Fin 3) (i : Fin (q+1)) (r : Fin K) (b : Bool) :
    keep (holds c j i r b).1 := by
  cases i using Fin.cases <;> trivial

theorem lit_keep (c : Lift.Clause A q K) (j : Fin 3) : keep (Lift.lit c j).1 := by
  cases c with
  | root => trivial
  | somePartner ch i b r p =>
    cases p with
    | first | last => trivial
    | step s =>
      fin_cases j
      · trivial
      · exact partner_keep _ _ _ _ _
      · trivial
  | onePartner =>
    fin_cases j <;> exact partner_keep _ _ _ _ _
  | sameColor =>
    fin_cases j
    · trivial
    · exact table_inside _ _
    · exact table_inside _ _
  | sameValue c t i r s b =>
    fin_cases j
    · trivial
    · exact holds_keep (A := A) c t i.castSucc r (!b)
    · exact holds_keep (A := A) c t i.succ s b
  | row => exact holds_keep _ _ _ _ _

/-- Project every discarded color to the corresponding row and color of the root. -/
noncomputable def clean (v : Var A q K) : {x : Var A q K // keep x} := by
  classical
  exact if h : keep v then ⟨v,h⟩ else by
    cases v with
    | color _ r w => exact ⟨.color .root r w, by trivial⟩
    | value | carried | matched | aux => exact False.elim (h trivial)

theorem clean_fixed (v : Var A q K) (h : keep v) : (clean v).val = v := by
  classical
  simp [clean,h]

def trimmed (q M : ℕ) (A : ThreeCNF) : ThreeCNF where
  Var := {v : Var A q (rows q M) // keep v}
  Clause := Lift.Clause A q (rows q M)
  lit c j := (⟨(Lift.lit c j).1, lit_keep c j⟩, (Lift.lit c j).2)

theorem trim_both (q M : ℕ) (A : ThreeCNF) : Both (lift q M A) (trimmed q M A) := by
  constructor
  · refine ⟨⟨clean,id,fun c j => ?_⟩⟩
    exact Prod.ext (Subtype.ext (clean_fixed _ (lit_keep c j)).symm) rfl
  · exact ⟨⟨Subtype.val,id,fun _ _ => rfl⟩⟩

#print axioms table_inside
#print axioms partner_keep
#print axioms holds_keep
#print axioms lit_keep
#print axioms clean_fixed
#print axioms trim_both
end Trim173
