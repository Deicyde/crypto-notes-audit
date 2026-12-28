import Encode
import Recurrence
import Transport

/- The new arithmetic family indexes precisely the clauses and all
the occurring variables of the repeatedly trimmed finite lift. -/
namespace Active173
open DepthHierarchy DepthHierarchy.Arithmetic DepthHierarchy.Arithmetic.Provable ArithCheck173
open Trim173

structure Match (η : Family) (a : ℕ) (A : ThreeCNF) where
  S : SectionOf η a A
  complete : Complete A
  onto : ∀ C, η.Has a C → ∃ c, S.E.row c = C

variable {η : Family} {a : ℕ} {A : ThreeCNF}

theorem Match.var_iff (T : Match η a A) (y : ℕ) : Used η a y ↔ ∃ v, T.S.E.var v = y := by
  constructor
  · intro h
    obtain ⟨C,hC,j,rfl⟩ := h.exists
    obtain ⟨c,rfl⟩ := T.onto C hC
    exact ⟨_,(T.S.E.half_row c j).symm⟩
  · rintro ⟨v,rfl⟩
    obtain ⟨c,j,rfl⟩ := T.complete v
    rw [← T.S.E.half_row c j]
    exact seen (T.S.E.has c) j

def Match.name (T : Match η a A) (v : A.Var) : {y : ℕ // Used η a y} :=
  ⟨T.S.E.var v,(T.var_iff _).mpr ⟨v,rfl⟩⟩

theorem Match.variables (T : Match η a A) : Function.Bijective T.name := by
  refine ⟨fun _ _ e => T.S.back.injective (congrArg Subtype.val e),?_⟩
  rintro ⟨y,hy⟩
  obtain ⟨v,eq⟩ := (T.var_iff y).mp hy
  exact ⟨v,Subtype.ext eq⟩

theorem Match.clauses (T : Match η a A) : Function.Bijective (encodeTriple T.S.E) := by
  refine ⟨T.S.injective,?_⟩
  rintro ⟨C,h⟩
  obtain ⟨c,eq⟩ := T.onto C h
  exact ⟨c,Subtype.ext eq⟩

theorem Match.at_position (T : Match η a A) (c : A.Clause) (j : Fin 3) :
    (encodeTriple T.S.E c).val j =
      literal (T.name (A.lit c j).1).val (A.lit c j).2 := rfl

theorem Match.first (a : ℕ) [NeZero a] : Nonempty (Match orderings a (OP a)) := by
  have : Nonempty (OP.Clause a) := ⟨.irreflexive 0⟩
  choose! clause reads using order_reads a
  let S : SectionOf orderings a (OP a) :=
    ⟨⟨writeOrderVar,order_small,order_has⟩,⟨readOrderingVar a,clause,reads⟩,
      order_back,order_unique a⟩
  refine ⟨⟨S,base_complete a,fun C h => ?_⟩⟩
  obtain ⟨c,eq⟩ := orderTriple_surjective a ⟨C,h⟩
  exact ⟨c,congrArg Subtype.val eq⟩

theorem Match.step (T : Match η a A) [NeZero a] : Nonempty (Match (next η) a (trimmed a a A)) := by
  have : Nonempty (Lift.Clause A a (Lift.rows a a)) := ⟨.root 0 0⟩
  choose! clause reads using T.S.lifted_reads
  let R : Reading (next η) a (lift a a A) :=
    ⟨T.S.R.liftVar,clause,fun C h => reads C (restrict_lift h)⟩
  let project : Hom (lift a a A) (trimmed a a A) :=
    ⟨clean,id,fun c j => Prod.ext (Subtype.ext (clean_fixed _ (lit_keep c j)).symm) rfl⟩
  let E : Encoding (next η) a (trimmed a a A) :=
    ⟨fun v => T.S.E.next v.val,fun v => T.S.E.next_bound v.val,next_has T.S.E T.complete⟩
  have back : Function.LeftInverse (reading project R).var E.var := by
    intro v
    apply Subtype.ext
    change (clean (T.S.R.liftVar (T.S.E.next v.val))).val = v.val
    rw [T.S.var_back v.val,clean_fixed v.val v.property]
  let S : SectionOf (next η) a (trimmed a a A) :=
    ⟨E,reading project R,back,Trim173.Gap.trimmed_distinct _ _ _ (NeZero.pos a)⟩
  exact ⟨⟨S,lift_complete a T.complete,covers T.S.E T.onto⟩⟩

theorem matched_family (a : ℕ) [NeZero a] : ∀ d, Nonempty (Match (family d) a (trimmedEta d a))
  | 0 => Match.first a
  | d+1 => (matched_family a d).elim fun T => T.step

theorem exact_size (d a : ℕ) [NeZero a] :
    Nat.card (Triples (family d) a) = Nat.card (trimmedEta d a).Clause ∧
    Nat.card {y : ℕ // Used (family d) a y} = Nat.card (trimmedEta d a).Var := by
  obtain ⟨T⟩ := matched_family a d
  exact ⟨(Nat.card_congr (Equiv.ofBijective _ T.clauses)).symm,
    (Nat.card_congr (Equiv.ofBijective _ T.variables)).symm⟩

#print axioms Match.var_iff
#print axioms Match.variables
#print axioms Match.clauses
#print axioms Match.at_position
#print axioms Match.first
#print axioms Match.step
#print axioms matched_family
#print axioms exact_size
end Active173
