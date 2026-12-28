import Lift
import Transport
import Space

namespace ArithCheck173
open ProofSystems DepthHierarchy DepthHierarchy.Arithmetic DepthHierarchy.Arithmetic.Provable
open Trim173

variable {η : Family} {a : ℕ} {A : ThreeCNF}

def send (E : Encoding η a A) : Hom A (coded η a) where
  var v := ⟨E.var v,Nat.lt_succ_of_le (E.bounded v)⟩
  clause c := ⟨writeRow A E.var c,E.has c⟩
  lit c j := by
    refine Prod.ext (Fin.ext (E.half_row c j)) ?_
    exact congrArg (fun p : ℕ × Bool => p.2) (read_literal (var := id) (x := E.var (A.lit c j).1)
      (v := E.var (A.lit c j).1) (b := (A.lit c j).2) rfl)

def read (R : Reading η a A) : Hom (coded η a) A where
  var v := R.var v.val
  clause c := R.clause c.val
  lit c j := (R.reads _ c.property j).symm

def SectionOf.retract (S : SectionOf η a A) : Retract A (coded η a) :=
  ⟨send S.E,read S.R,S.back,S.clause_id⟩

theorem nested (d a : ℕ) [NeZero a] :
    Nonempty (Retract (eta d a) (coded (etaFamily d) a)) ∧
    Nonempty (Retract (trimmedEta d a) (coded (etaFamily d) a)) := by
  obtain ⟨S⟩ := full a d
  exact ⟨⟨S.retract⟩,⟨(Retract.iter (OP a) a a d).comp S.retract⟩⟩

theorem all_reductions (d a : ℕ) [NeZero a] (Q : Arithmetic.Formula 2) (k : ℕ) :
    (Nonempty (SearchReduction (coded (etaFamily d) a) Q k) ↔
      Nonempty (SearchReduction (eta d a) Q k)) ∧
    (Nonempty (SearchReduction (coded (etaFamily d) a) Q k) ↔
      Nonempty (SearchReduction (trimmedEta d a) Q k)) := by
  obtain ⟨⟨r⟩,⟨s⟩⟩ := nested d a
  exact ⟨⟨Nonempty.map (transport r.proj),Nonempty.map (transport r.incl)⟩,
    ⟨Nonempty.map (transport s.proj),Nonempty.map (transport s.incl)⟩⟩

theorem common_bound (d : ℕ) {Q : Arithmetic.Formula 2} (hQ : IsSigma 1 Q)
    (total : ProvesTotal (d+1) Q) :
    ∃ c : ℕ, ∀ a k : ℕ,
      (SearchReduction (coded (etaFamily d) a) Q k → a ≤ (k+2)^c) ∧
      (SearchReduction (eta d a) Q k → a ≤ (k+2)^c) ∧
      (SearchReduction (trimmedEta d a) Q k → a ≤ (k+2)^c) := by
  obtain ⟨c,hard⟩ := shared_bound d hQ total
  refine ⟨c,fun a k => ⟨fun r => ?_,hard a k⟩⟩
  by_cases zero : a = 0
  · exact zero ▸ Nat.zero_le _
  have : NeZero a := ⟨zero⟩
  exact ((all_reductions d a Q k).1.mp ⟨r⟩).elim (hard a k).1

#print axioms send
#print axioms read
#print axioms SectionOf.retract
#print axioms nested
#print axioms all_reductions
#print axioms common_bound
end ArithCheck173
