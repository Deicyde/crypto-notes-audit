import Family
import Occurs
import Lift
import Surj

/-! Exact coverage of the guarded clause predicate. The forward case
decomposition follows the checked lift in arith173/Lift.lean. The reverse
argument only needs coverage of the previous clauses. -/
namespace Active173
open ArithCheck173 ProofSystems DepthHierarchy DepthHierarchy.Arithmetic
  DepthHierarchy.Arithmetic.Provable

variable {η : Family} {a : ℕ} {A : ThreeCNF} (E : Encoding η a A)

/-- Every typed variable maps to an address that occurs in an arithmetic clause. -/
theorem used_of_complete (all : Complete A) (v : A.Var) : Used η a (E.var v) := by
  obtain ⟨c,j,rfl⟩ := all v
  exact η.some (E.has c) ⟨j,E.half_row c j⟩

/-- Conversely, a used address can be recovered from any covering of
the clause predicate. Unused numerical addresses need no preimage. -/
theorem used_has_preimage (hc : ∀ C, η.Has a C → ∃ c, E.row c = C)
    {y : ℕ} (h : Used η a y) : ∃ v, E.var v = y := by
  obtain ⟨C,hC,j,hj⟩ := h.exists
  obtain ⟨c,rfl⟩ := hc C hC
  exact ⟨(A.lit c j).1,(E.half_row c j).symm.trans hj⟩

theorem guarded_chain (all : Complete A) (ch : Lift.Chain A) (C : Fin 3 → ℕ)
    (h : ChainClause a (E.chain ch) C) : Select η a C := by
  cases ch with
  | toVar y => exact .inr (.inl ⟨_,E.bounded y,used_of_complete E all y,h⟩)
  | toClause c j => exact .inr (.inr (η.some (E.has c) (.inr ⟨j,.inl h⟩)))

theorem next_has (all : Complete A) (c : Lift.Clause A a (Lift.rows a a)) :
    (next η).Has a (writeRow (lift a a A) E.next c) := by
  change Select η a (fun j => writeLit E.next (Lift.lit c j))
  cases c with
  | root r w =>
    refine .inl ⟨r.val,r.isLt,w.val,w.isLt,r.val / a,Nat.div_le_self _ _,
      r.val % a,Nat.mod_lt _ (Nat.zero_lt_of_lt w.isLt),(Nat.div_add_mod r.val a).symm,?_⟩
    funext j
    by_cases h : r.val = 0
    · fin_cases j <;> simp [Lift.lit,writeLit,Encoding.next,Encoding.table,unitClause,h]
    · by_cases e : r.val % a = w.val <;> fin_cases j <;> simp [Lift.lit,writeLit,Encoding.next,Encoding.table,unitClause,h,e]
  | somePartner ch i b r p =>
    refine guarded_chain E all ch _ ⟨i.val,i.isLt,r.val,r.isLt,b,.inl ?_⟩
    exact write_split E.next (tuple [(E.chain ch).name,i.val,b.toNat,r.val])
      (Lift.Var.aux ch i b r) (fun s => (Lift.partner ch i b r s,true))
      (fun s => literal (partner (E.chain ch) i.val b r.val s) true)
      (fun _ => rfl) (fun s => congrArg (fun x => literal x true) (E.partner_at ch i b r s)) p
  | onePartner ch i b r s t ne =>
    refine guarded_chain E all ch _ ⟨i.val,i.isLt,r.val,r.isLt,b,.inr (.inl
      ⟨s.val,s.isLt,t.val,t.isLt,fun e => ne (Fin.ext e),?_⟩)⟩
    funext j
    fin_cases j <;> simp [Lift.lit,writeLit,Encoding.partner_at]
  | sameColor ch i r s w b =>
    refine guarded_chain E all ch _ ⟨i.val,i.isLt,r.val,r.isLt,b,.inr (.inr
      ⟨s.val,s.isLt,w.val,w.isLt,?_⟩)⟩
    funext j
    fin_cases j <;> simp [Lift.lit,writeLit,Encoding.next,Encoding.table_at]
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

theorem covers (hc : ∀ C, η.Has a C → ∃ c, E.row c = C) (C : Fin 3 → ℕ)
    (h : (next η).Has a C) : ∃ c, writeRow (lift a a A) E.next c = C := by
  change Select η a C at h
  obtain h | ⟨y,_,used,h⟩ | h := h
  · exact E.covers_root h
  · obtain ⟨v,rfl⟩ := used_has_preimage E hc used
    exact E.covers_chain (.toVar v) h
  · obtain ⟨D,hD,h⟩ := h.exists
    obtain ⟨c,rfl⟩ := hc D hD
    obtain h | ⟨j,h|h⟩ := h
    · exact E.covers_row c h
    · exact E.covers_chain (.toClause c j) h
    · exact E.covers_value c j h

#print axioms used_of_complete
#print axioms used_has_preimage
#print axioms guarded_chain
#print axioms next_has
#print axioms covers
end Active173
