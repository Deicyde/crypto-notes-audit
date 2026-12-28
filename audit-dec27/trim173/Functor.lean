import Maps
import DepthHierarchy.Formulas.Lift

/-! Transport the named variables and clauses through the actual lift,
including the rows of a matching and every piece of a split clause.
No positivity or injectivity assumptions are used. -/

namespace Trim173
open ProofSystems DepthHierarchy

variable {A B : ThreeCNF} {q K : ℕ}

namespace Hom
open DepthHierarchy.Lift
variable (f : Hom A B)

def chain : Chain A → Chain B
  | .toVar y => .toVar (f.var y)
  | .toClause c j => .toClause (f.clause c) j

def table : Table A q → Table B q
  | .root => .root
  | .ofVar y => .ofVar (f.var y)
  | .ofClause c => .ofClause (f.clause c)
  | .inner ch i => .inner (f.chain ch) i

def liftedVar : Var A q K → Var B q K
  | .color X r w => .color (f.table X) r w
  | .value y r => .value (f.var y) r
  | .carried c j i r => .carried (f.clause c) j i r
  | .matched ch i r s => .matched (f.chain ch) i r s
  | .aux ch i b r s => .aux (f.chain ch) i b r s

def liftedClause : Lift.Clause A q K → Lift.Clause B q K
  | .root r w => .root r w
  | .somePartner ch i b r p => .somePartner (f.chain ch) i b r p
  | .onePartner ch i b r s t h => .onePartner (f.chain ch) i b r s t h
  | .sameColor ch i r s w b => .sameColor (f.chain ch) i r s w b
  | .sameValue c j i r s b => .sameValue (f.clause c) j i r s b
  | .row c r => .row (f.clause c) r

theorem table_eq (ch : Chain A) (i : Fin (q+1)) :
    (f.chain ch).table i = f.table (ch.table i) := by
  unfold Chain.table
  split
  · cases ch with
    | toVar => rfl
    | toClause c j => simp only [chain, Chain.source, f.lit, table]
  · split
    · cases ch <;> rfl
    · rfl

theorem partner_eq (ch : Chain A) (i : Fin q) (b : Bool) (r s : Fin K) :
    partner (f.chain ch) i b r s = f.liftedVar (partner ch i b r s) := by
  cases b <;> rfl

theorem holds_eq (c : A.Clause) (j : Fin 3) (i : Fin (q+1)) (r : Fin K) (b : Bool) :
    holds (τ := B) (f.clause c) j i r b =
      (f.liftedVar (holds (τ := A) c j i r b).1, (holds (τ := A) c j i r b).2) := by
  cases i using Fin.cases with
  | zero => simp only [holds, Fin.cases_zero, f.lit, liftedVar]
  | succ i => rfl

theorem liftedLit (c : Lift.Clause A q K) (j : Fin 3) :
    Lift.lit (f.liftedClause c) j =
      (f.liftedVar (Lift.lit c j).1, (Lift.lit c j).2) := by
  cases c with
  | root => rfl
  | somePartner ch i b r p =>
    cases p with
    | first | last => rfl
    | step s =>
      cases b <;> fin_cases j <;> rfl
  | onePartner ch i b r s t h => cases b <;> fin_cases j <;> rfl
  | sameColor ch i r s w b =>
    fin_cases j
    · rfl
    · exact congrArg (fun X => (Var.color X r w, !b)) (f.table_eq ch i.castSucc)
    · exact congrArg (fun X => (Var.color X s w, b)) (f.table_eq ch i.succ)
  | sameValue c k i r s b =>
    fin_cases j
    · rfl
    · exact f.holds_eq c k i.castSucc r (!b)
    · exact f.holds_eq c k i.succ s b
  | row c r => exact f.holds_eq c j (Fin.last q) r true

def liftMap (q M : ℕ) : Hom (lift q M A) (lift q M B) where
  var := f.liftedVar
  clause := f.liftedClause
  lit := f.liftedLit

end Hom

theorem Both.liftMap (h : Both A B) (q M : ℕ) : Both (lift q M A) (lift q M B) := by
  obtain ⟨⟨f⟩,⟨g⟩⟩ := h
  exact ⟨⟨f.liftMap q M⟩,⟨g.liftMap q M⟩⟩

#print axioms Hom.table_eq
#print axioms Hom.partner_eq
#print axioms Hom.holds_eq
#print axioms Hom.liftedLit
#print axioms Hom.liftMap
#print axioms Both.liftMap
end Trim173
