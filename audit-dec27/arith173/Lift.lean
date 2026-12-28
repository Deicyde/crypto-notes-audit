import Order
import Names

/- In the reverse direction, every clause of the typed finite lift
has an actual code in the arithmetic family. -/
namespace ArithCheck173
open ProofSystems DepthHierarchy DepthHierarchy.Arithmetic DepthHierarchy.Arithmetic.Provable
variable {η : Family} {a : ℕ} {A : ThreeCNF}

namespace Encoding
variable (E : Encoding η a A)

theorem chains (ch : Lift.Chain A) (C : Fin 3 → ℕ) (h : ChainClause a (E.chain ch) C) :
    LiftClause η a C := by
  cases ch with
  | toVar y => exact .inr (.inl ⟨_,E.bounded y,h⟩)
  | toClause c j => exact .inr (.inr (η.some (E.has c) (.inr ⟨j,.inl h⟩)))

theorem next_has (c : Lift.Clause A a (Lift.rows a a)) :
    η.lift.Has a (writeRow (lift a a A) E.next c) := by
  change LiftClause η a (fun j => writeLit E.next (Lift.lit c j))
  cases c with
  | root r w =>
    refine .inl ⟨r.val,r.isLt,w.val,w.isLt,r.val / a,Nat.div_le_self _ _,
      r.val % a,Nat.mod_lt _ (Nat.zero_lt_of_lt w.isLt),(Nat.div_add_mod r.val a).symm,?_⟩
    funext j
    by_cases h : r.val = 0
    · fin_cases j <;> simp [Lift.lit,writeLit,next,table,unitClause,h]
    · by_cases e : r.val % a = w.val <;> fin_cases j <;> simp [Lift.lit,writeLit,next,table,unitClause,h,e]
  | somePartner ch i b r p =>
    refine E.chains ch _ ⟨i.val,i.isLt,r.val,r.isLt,b,.inl ?_⟩
    exact write_split E.next (tuple [(E.chain ch).name,i.val,b.toNat,r.val])
      (Lift.Var.aux ch i b r) (fun s => (Lift.partner ch i b r s,true))
      (fun s => literal (partner (E.chain ch) i.val b r.val s) true)
      (fun _ => rfl) (fun s => congrArg (fun x => literal x true) (E.partner_at ch i b r s)) p
  | onePartner ch i b r s t ne =>
    refine E.chains ch _ ⟨i.val,i.isLt,r.val,r.isLt,b,.inr (.inl
      ⟨s.val,s.isLt,t.val,t.isLt,fun e => ne (Fin.ext e),?_⟩)⟩
    funext j
    fin_cases j <;> simp [Lift.lit,writeLit,partner_at]
  | sameColor ch i r s w b =>
    refine E.chains ch _ ⟨i.val,i.isLt,r.val,r.isLt,b,.inr (.inr
      ⟨s.val,s.isLt,w.val,w.isLt,?_⟩)⟩
    funext j
    fin_cases j <;> simp [Lift.lit,writeLit,next,table_at]
  | sameValue c j i r s b =>
    refine .inr (.inr (η.some (E.has c) (.inr ⟨j,.inr
      ⟨i.val,i.isLt,r.val,r.isLt,s.val,s.isLt,b,?_⟩⟩)))
    funext p
    fin_cases p
    · rfl
    · exact E.holds_at c j i.castSucc r (!b)
    · exact E.holds_at c j i.succ s b
  | row c r =>
    refine .inr (.inr (η.some (E.has c) (.inl ⟨r.val,r.isLt,?_⟩)))
    funext p
    fin_cases p <;> exact E.holds_at c _ (Fin.last a) r true

def raised : Encoding η.lift a (lift a a A) :=
  ⟨E.next,E.next_bound,E.next_has⟩

#print axioms chains
#print axioms next_has
end Encoding

namespace SectionOf
variable (S : SectionOf η a A) [NeZero a]

theorem lifted_reads : ∀ C, η.lift.Has a C →
    ∃ c : Lift.Clause A a (Lift.rows a a), ReadsAs S.R.liftVar C (Lift.lit c) := by
  rintro C (h | ⟨y,_,h⟩ | h)
  · exact S.R.reads_rootClause h
  · exact S.R.reads_chainClause (S.R.reads_varChain y) h
  · obtain ⟨c,hc,h | ⟨j,h | h⟩⟩ := h.exists
    exacts [S.R.reads_rowClause hc h,S.R.reads_chainClause (S.R.reads_clauseChain hc j) h,
      S.R.reads_valueClause hc h]

include S in
theorem raised : Nonempty (SectionOf η.lift a (lift a a A)) := by
  have : Nonempty (Lift.Clause A a (Lift.rows a a)) := ⟨.root 0 0⟩
  choose! clause reads using S.lifted_reads
  exact ⟨⟨S.E.raised,⟨S.R.liftVar,clause,reads⟩,S.var_back,Trim173.distinct _ a a (NeZero.pos a)⟩⟩

#print axioms lifted_reads
#print axioms raised
end SectionOf

theorem full (a : ℕ) [NeZero a] (d : ℕ) : Nonempty (SectionOf (etaFamily d) a (eta d a)) := by
  induction d with
  | zero => exact ordering_section a
  | succ d ih => exact ih.elim fun S => S.raised

#print axioms full
end ArithCheck173
