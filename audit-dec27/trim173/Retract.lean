import Iterate
import DepthHierarchy.Numbering.Listing

/- Preserve identifiers as well as their contents. In particular, the
printed formula embeds as a literal subfamily of the native one. -/
namespace Trim173
open DepthHierarchy
open DepthHierarchy.Lift

structure Retract (A B : ThreeCNF) where
  incl : Hom A B
  proj : Hom B A
  var_id : ∀ x, proj.var (incl.var x) = x
  clause_id : ∀ c, proj.clause (incl.clause c) = c

namespace Retract
variable {A B C : ThreeCNF} {q K : ℕ}

def refl (A : ThreeCNF) : Retract A A :=
  ⟨Hom.refl A, Hom.refl A, fun _ => rfl, fun _ => rfl⟩

def comp (f : Retract A B) (g : Retract B C) : Retract A C where
  incl := f.incl.thenMap g.incl
  proj := g.proj.thenMap f.proj
  var_id x := by simp only [Hom.thenMap, Function.comp_apply, g.var_id, f.var_id]
  clause_id c := by simp only [Hom.thenMap, Function.comp_apply, g.clause_id, f.clause_id]

noncomputable def one (A : ThreeCNF) (q M : ℕ) : Retract (trimmed q M A) (lift q M A) where
  incl := ⟨Subtype.val,id,fun _ _ => rfl⟩
  proj := ⟨clean,id,fun c j => Prod.ext (Subtype.ext (clean_fixed _ (lit_keep c j)).symm) rfl⟩
  var_id x := Subtype.ext (clean_fixed _ x.property)
  clause_id _ := rfl

variable (f : Retract A B)

theorem chain_id (ch : Chain A) : f.proj.chain (f.incl.chain ch) = ch := by
  cases ch <;> simp only [Hom.chain, f.var_id, f.clause_id]

theorem table_id (t : Table A q) : f.proj.table (f.incl.table t) = t := by
  cases t <;> simp only [Hom.table, f.var_id, f.clause_id, f.chain_id]

theorem liftedVar_id (v : Var A q K) : f.proj.liftedVar (f.incl.liftedVar v) = v := by
  cases v <;> simp only [Hom.liftedVar, f.var_id, f.clause_id, f.chain_id, f.table_id]

theorem liftedClause_id (c : Lift.Clause A q K) :
    f.proj.liftedClause (f.incl.liftedClause c) = c := by
  cases c <;> simp only [Hom.liftedClause, f.clause_id, f.chain_id]

def full (q M : ℕ) : Retract (lift q M A) (lift q M B) :=
  ⟨f.incl.liftMap q M, f.proj.liftMap q M, f.liftedVar_id, f.liftedClause_id⟩

noncomputable def nextLift (q M : ℕ) : Retract (trimmed q M A) (lift q M B) :=
  (one A q M).comp (f.full q M)

noncomputable def iter (A : ThreeCNF) (q M : ℕ) (d : ℕ) :
    Retract (trimmedTimes q M A d) (liftTimes q M A d) := by
  induction d with
  | zero => exact refl A
  | succ d ih => exact ih.nextLift q M

noncomputable def actual (d k n : ℕ) : Retract (paper d k n) (separating d k n) := by
  let h := 8*n
  let D := k*h
  exact (iter (OP (D*h)) (D*h) (2^14*D) d).nextLift k (2^14*k)

include f in
theorem counts : Nat.card A.Var ≤ Nat.card B.Var ∧ Nat.card A.Clause ≤ Nat.card B.Clause := by
  exact ⟨Nat.card_le_card_of_injective f.incl.var (Function.LeftInverse.injective f.var_id),
    Nat.card_le_card_of_injective f.incl.clause (Function.LeftInverse.injective f.clause_id)⟩

end Retract

/-- The paper counts declared variables plus clause identifiers, including repeats. -/
noncomputable def paperSize (A : ThreeCNF) := Nat.card A.Var + Nat.card A.Clause

private theorem list_bound {α β : Type} [Finite α] (L : List β) (f : α → β)
    (inj : Function.Injective f) (mem : ∀ x, f x ∈ L) : Nat.card α ≤ L.length := by
  classical
  let g : α → ↥L.toFinset := fun x => ⟨f x, List.mem_toFinset.mpr (mem x)⟩
  have gi : Function.Injective g := fun _ _ e => inj (congrArg Subtype.val e)
  have b := Nat.card_le_card_of_injective g gi
  have count : Nat.card (↥L.toFinset) = L.toFinset.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [count] at b
  exact b.trans (List.toFinset_card_le L)

theorem listing_bound {A : ThreeCNF} {L : Listing ℕ} {name label}
    (h : L.Lists A name label) : paperSize A < L.weight := by
  have v := list_bound L.1 name h.name_injective (fun x => (h.vars _).mpr ⟨x,rfl⟩)
  have inj : Function.Injective (Listing.entry (τ := A) name label) :=
    fun _ _ e => h.label_injective (congrArg Prod.fst e)
  have c := list_bound L.2 _ inj (fun x => (h.clauses _).mpr ⟨x,rfl⟩)
  exact Nat.lt_succ_of_le (Nat.add_le_add v c)

theorem printed_bound (d k n : ℕ) {L : Listing ℕ} {name label}
    (h : L.Lists (separating d k n) name label) : paperSize (paper d k n) < L.weight := by
  obtain ⟨v,c⟩ := (Retract.actual d k n).counts
  exact lt_of_le_of_lt (Nat.add_le_add v c) (listing_bound h)

#print axioms Retract.one
#print axioms Retract.liftedVar_id
#print axioms Retract.liftedClause_id
#print axioms Retract.actual
#print axioms Retract.counts
#print axioms listing_bound
#print axioms printed_bound
end Trim173
