import Retract
import Distinct

/- A named clause really is lost after a previous lift. The spare
inner table at index zero gives an explicit missing chain next time. -/
namespace Trim173.Gap
open DepthHierarchy DepthHierarchy.Lift

variable {A B : ThreeCNF} {q K : ℕ}

theorem trimmed_distinct (A : ThreeCNF) (q M : ℕ) (pos : 0 < q) :
    Function.Injective (trimmed q M A).clause := by
  intro c d h
  apply distinct A q M pos
  exact congrArg (fun C : ProofSystems.Clause (trimmed q M A).Var =>
    C.map (fun l => (l.1.val,l.2))) h

theorem keep_incl (f : Hom A B) (x : Var A q K) (hx : keep x) : keep (f.liftedVar x) := by
  cases x with
  | color X r w => cases X <;> exact hx
  | _ => trivial

theorem missing (r : Retract A B) (q M : ℕ) (pos : 0 < q) (y : B.Var) :
    ¬ Function.Surjective (r.nextLift q M).incl.var := by
  let v : Var B q (rows q M) :=
    .color (.inner (.toVar y) 0) ⟨0,Nat.succ_pos _⟩ ⟨0,pos⟩
  have off : ¬ keep v := by simp [v,keep,inside]
  intro surj
  obtain ⟨x,h⟩ := surj v
  exact off (h ▸ (show keep ((r.nextLift q M).incl.var x) from keep_incl r.incl x.val x.property))

theorem more (r : Retract A B) (k M : ℕ) (hk : 0 < k)
    (miss : ¬ Function.Surjective r.incl.var) :
    Nat.card (trimmed k M A).Clause < Nat.card (lift k M B).Clause := by
  have strict : ¬ Function.Surjective (r.nextLift k M).incl.clause := by
    intro surj
    apply miss
    intro x
    let i : Fin k := ⟨0,hk⟩
    let z : Fin (rows k M) := ⟨0,Nat.succ_pos _⟩
    obtain ⟨c,h⟩ := surj (Lift.Clause.sameColor (.toVar x) i z z i true)
    change r.incl.liftedClause c = Lift.Clause.sameColor (.toVar x) i z z i true at h
    cases c with
    | sameColor ch j v w t b =>
      have eq : r.incl.chain ch = Chain.toVar x := (Lift.Clause.sameColor.inj h).1
      cases ch with
      | toVar y => exact ⟨y,Chain.toVar.inj eq⟩
      | toClause => contradiction
    | _ => contradiction
  let _ := Fintype.ofFinite (trimmed k M A).Clause
  let _ := Fintype.ofFinite (lift k M B).Clause
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_not_surjective _
    (Function.LeftInverse.injective (r.nextLift k M).clause_id) strict

theorem seed (q M d : ℕ) (pos : 0 < q) :
    Nonempty (liftTimes q M (OP q) d).Var := by
  let i : Fin q := ⟨0,pos⟩
  cases d with
  | zero => exact ⟨OP.Var.precedes i i⟩
  | succ d => exact ⟨Var.color .root ⟨0,Nat.succ_pos _⟩ i⟩

theorem strict (d k n : ℕ) (hk : 1 ≤ k) (hn : 2 ≤ n) :
    Nat.card (paper (d+1) k n).Clause < Nat.card (separating (d+1) k n).Clause := by
  let m := k * (8*n) * (8*n)
  let M := 2^14 * (k*(8*n))
  have pos : 0 < m := by unfold m; positivity
  obtain ⟨y⟩ := seed m M d pos
  exact more ((Retract.iter (OP m) m M d).nextLift m M) k (2^14*k) hk
    (missing _ _ _ pos y)

theorem first (k n : ℕ) :
    Nat.card (paper 0 k n).Clause = Nat.card (separating 0 k n).Clause := rfl

theorem full_unique (d k n : ℕ) (hk : 1 ≤ k) : Function.Injective (separating d k n).clause :=
  distinct _ k (2^14*k) hk

theorem paper_unique (d k n : ℕ) (hk : 1 ≤ k) : Function.Injective (paper d k n).clause :=
  trimmed_distinct _ k (2^14*k) hk

#print axioms trimmed_distinct
#print axioms keep_incl
#print axioms missing
#print axioms more
#print axioms strict
#print axioms first
#print axioms full_unique
#print axioms paper_unique
end Trim173.Gap
