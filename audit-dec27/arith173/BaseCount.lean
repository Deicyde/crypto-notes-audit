import Order
import Padding
import Sizes

/-! At depth zero the arithmetic predicate has exactly the typed
ordering clauses. Distinct triples count once, irrespective of how
many proofs of membership are available. -/
namespace ArithCheck173
open DepthHierarchy DepthHierarchy.Arithmetic DepthHierarchy.Arithmetic.Provable

def orderTriple (a : ℕ) (c : (OP a).Clause) : Triples (etaFamily 0) a :=
  ⟨writeRow (OP a) writeOrderVar c, order_has c⟩

theorem orderTriple_surjective (a : ℕ) : Function.Surjective (orderTriple a) := by
  rintro ⟨C, h⟩
  change OrderingClause a C at h
  obtain ⟨x,hx,h⟩ := h
  lift x to Fin a using hx
  obtain rfl | ⟨y,hy,z,hz,rfl⟩ | rfl | ⟨j,hj,rfl⟩ | rfl := h
  · refine ⟨OP.Clause.irreflexive x, Subtype.ext ?_⟩
    funext i
    fin_cases i <;> rfl
  · lift y to Fin a using hy
    lift z to Fin a using hz
    refine ⟨OP.Clause.transitive x y z, Subtype.ext ?_⟩
    funext i
    fin_cases i <;> rfl
  · refine ⟨OP.Clause.notMinimal x .first, Subtype.ext ?_⟩
    funext i
    fin_cases i <;> rfl
  · lift j to Fin a using hj
    refine ⟨OP.Clause.notMinimal x (.step j), Subtype.ext ?_⟩
    funext i
    fin_cases i <;> rfl
  · refine ⟨OP.Clause.notMinimal x .last, Subtype.ext ?_⟩
    funext i
    fin_cases i <;> rfl

theorem orderTriple_injective (a : ℕ) [NeZero a] :
    Function.Injective (orderTriple a) := by
  have : Nonempty (OP.Clause a) := ⟨.irreflexive 0⟩
  choose! clause reads using order_reads a
  let S : SectionOf orderings a (OP a) :=
    ⟨⟨writeOrderVar,order_small,order_has⟩,⟨readOrderingVar a,clause,reads⟩,
      order_back,order_unique a⟩
  have back (c : (OP a).Clause) : clause (orderTriple a c).val = c := S.clause_id c
  intro c d eq
  exact (back c).symm.trans ((congrArg (fun t : Triples (etaFamily 0) a => clause t.val) eq).trans (back d))

theorem base_count (a : ℕ) [NeZero a] :
    Nat.card (Triples (etaFamily 0) a) = a + a*a*a + a*(a+2) := by
  let e := Equiv.ofBijective (orderTriple a) ⟨orderTriple_injective a, orderTriple_surjective a⟩
  exact (Nat.card_congr e.symm).trans (op_clauses a)

theorem triples_nonempty (d a : ℕ) [NeZero a] :
    Nonempty (Triples (etaFamily d) a) := by
  cases d with
  | zero => exact ⟨orderTriple a (OP.Clause.irreflexive 0)⟩
  | succ d => exact ⟨⟨endpoint 0, endpoint_mem (etaFamily d) (NeZero.pos a) (Nat.zero_le _)⟩⟩

#print axioms orderTriple_surjective
#print axioms orderTriple_injective
#print axioms base_count
#print axioms triples_nonempty
end ArithCheck173
