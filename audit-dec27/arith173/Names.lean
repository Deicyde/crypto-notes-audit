import Codes

/- Give every formal variable a bounded arithmetic name, including
variables whose unused colors can create chains in a later lift. -/
namespace ArithCheck173
open ProofSystems DepthHierarchy DepthHierarchy.Arithmetic DepthHierarchy.Arithmetic.Provable
variable {η : Family} {a : ℕ} {A : ThreeCNF}

namespace Encoding
variable (E : Encoding η a A)

def row (c : A.Clause) : Fin 3 → ℕ := writeRow A E.var c

def chain : Lift.Chain A → Chain ℕ
  | .toVar y => varChain (E.var y)
  | .toClause c j => clauseChain (E.row c) j

def table : Lift.Table A a → ℕ
  | .root => tuple []
  | .ofVar y => tuple [E.var y]
  | .ofClause c => tuple [E.row c 0,E.row c 1,E.row c 2]
  | .inner ch i => tuple [(E.chain ch).name,i.val]

def next : Lift.Var A a (Lift.rows a a) → ℕ
  | .color X r w => color (E.table X) r.val w.val
  | .value y r => value (E.var y) r.val
  | .carried c j i r => tuple [E.row c 0,E.row c 1,E.row c 2,j.val,i.val+1,r.val]
  | .matched ch i r s => matched (E.chain ch) i.val r.val s.val
  | .aux ch i b r s => pair s.val (tuple [(E.chain ch).name,i.val,b.toNat,r.val])

theorem half_row (c : A.Clause) (j : Fin 3) :
    half (E.row c j) = E.var (A.lit c j).1 := by
  unfold row writeRow writeLit literal
  cases (A.lit c j).2 <;> simp

theorem table_at (ch : Lift.Chain A) (i : Fin (a+1)) :
    E.table (ch.table i) = (E.chain ch).table a i.val := by
  unfold Lift.Chain.table Chain.table
  split_ifs <;> cases ch <;>
    simp only [Lift.Chain.source,Lift.Chain.target,table,chain,varChain,clauseChain,half_row]

theorem partner_at (ch : Lift.Chain A) (i : Fin a) (f : Bool) (r s : Fin (Lift.rows a a)) :
    E.next (Lift.partner ch i f r s) = partner (E.chain ch) i.val f r.val s.val := by
  cases f <;> rfl

theorem holds_at (c : A.Clause) (j : Fin 3) (i : Fin (a+1)) (r : Fin (Lift.rows a a)) (b : Bool) :
    writeLit E.next (Lift.holds c j i r b) = holds (E.row c) j i.val r.val b := by
  cases i using Fin.cases with
  | zero =>
    simp only [holds,Fin.val_zero,ite_true,half_row,Lift.holds,Fin.cases_zero,writeLit,next]
    cases hb : (A.lit c j).2 <;> cases b <;>
      simp [row,writeRow,writeLit,hb,literal]
  | succ i => simp [Lift.holds,writeLit,next,holds]

theorem small_row (c : A.Clause) : ∀ j, E.row c j ≤ η.bound a := η.le_bound (E.has c)

private theorem index_bound {n : ℕ} (i : Fin (a+1)) : Built (η.bound a) a n i.val := by
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ i.isLt) with h|h
  · rw [h]
    exact .self
  · exact .index h

private theorem aux_bound {n : ℕ} (i : Fin (Lift.rows a a + 1)) :
    Built (η.bound a) a n i.val := by
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ i.isLt) with h|h
  · rw [h]
    exact .rows
  · exact .row h

private theorem digit_nat {n : ℕ} (j : Fin 3) (h : 2 ≤ n) : Built (η.bound a) a n j.val := by
  simpa using (Built.natCast (a := a) (V := η.bound a) (k := j.val) (n := n) (by omega))

private theorem bit_nat {n : ℕ} (b : Bool) (h : 1 ≤ n) : Built (η.bound a) a n b.toNat := by
  simpa using (Built.natCast (a := a) (V := η.bound a) (k := b.toNat) (n := n)
    (b.toNat_le.trans h))

/- As in the pinned Uniform.lean, follow the constructors of the code. -/
local macro "bound_name" : tactic => `(tactic|
  (simp only [next,table,chain,color,value,matched,varChain,clauseChain]
   repeat' with_reducible first
    | apply Built.cons | apply Built.nil | apply Built.pair | apply Built.succ
    | apply Built.digit | apply Built.bit | (apply digit_nat; decide) | (apply bit_nat; decide) | apply Built.zero
    | apply index_bound | apply aux_bound
    | exact Built.row (Fin.isLt _) | exact Built.index (Fin.isLt _)
    | exact Built.old (Encoding.bounded _ _) | exact Built.old (small_row _ _ _)))

theorem next_bound (v : Lift.Var A a (Lift.rows a a)) : E.next v ≤ η.lift.bound a := by
  apply Built.le (n := 10) (V := η.bound a) (a := a)
  cases v with
  | color X r w =>
    cases X with
    | inner ch i => cases ch <;> bound_name
    | _ => bound_name
  | value | carried => bound_name
  | matched ch | aux ch => cases ch <;> bound_name

end Encoding

namespace SectionOf
variable (S : SectionOf η a A)

theorem chain_back (ch : Lift.Chain A) : S.R.chain (S.E.chain ch).name = ch := by
  cases ch with
  | toVar y => exact (S.R.reads_varChain (S.E.var y)).name.trans (congrArg Lift.Chain.toVar (S.back y))
  | toClause c j =>
    exact (S.R.reads_clauseChain (S.E.has c) j).name.trans
      (congrArg (fun x => Lift.Chain.toClause x j) (S.clause_id c))

theorem row_back (c : A.Clause) :
    S.R.clause ![S.E.row c 0,S.E.row c 1,S.E.row c 2] = c := by
  rw [triple_entries]
  exact S.clause_id c

theorem table_back (X : Lift.Table A a) : S.R.table (S.E.table X) = X := by
  cases X <;> simp [Encoding.table,Reading.table,S.back _,S.chain_back,S.row_back]

theorem var_back [NeZero a] : Function.LeftInverse S.R.liftVar S.E.next := by
  intro v
  cases v with
  | aux ch i b r s =>
    cases b <;> simp [Encoding.next,Reading.liftVar,S.chain_back]
  | _ => simp [Encoding.next,Reading.liftVar,value,color,matched,S.back _,S.chain_back,
      S.row_back,S.table_back]

#print axioms Encoding.half_row
#print axioms Encoding.table_at
#print axioms Encoding.partner_at
#print axioms Encoding.holds_at
#print axioms Encoding.next_bound
#print axioms chain_back
#print axioms row_back
#print axioms table_back
#print axioms var_back
end SectionOf
end ArithCheck173
