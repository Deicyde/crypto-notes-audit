import Answers
import Identical

/- Different answers even with the very same assignment. The guarded
relation is a strict subset at all positive input sizes after one or
more lifts. Both relations are interpreted on numerical answer codes. -/
namespace Active173
open DepthHierarchy DepthHierarchy.Arithmetic DepthHierarchy.Arithmetic.Provable ArithCheck173

theorem narrow (d : ℕ) {a : ℕ} (ha : 0 < a) (α : ℕ → Prop) :
    Nat.card (Accepted (family d) α a) ≤ cap a ^ (6*(d+1)) := by
  have : NeZero a := ⟨ha.ne'⟩
  refine (few _ _ ha).trans ?_
  rw [(exact_size d a).1]
  exact (Trim173.Retract.iter (OP a) a a d).counts.2.trans (ordinary d ha).2.2

theorem answer_gap (d : ℕ) {a : ℕ} (ha : 0 < a) (α : ℕ → Prop) :
    Nat.card (Accepted (family (d+1)) α a) * cap a ^ (1024^(d+1)-6*(d+2)) <
      Nat.card (Accepted (etaFamily (d+1)) (fun _ => True) a) := by
  have exponent : 6*(d+2) ≤ 1024^(d+1) := by have := depth_margin d; omega
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (narrow (d+1) ha α)) ?_
  rw [← pow_add,Nat.add_sub_of_le exponent]
  exact many d ha

private theorem missing (p q : ℕ → Prop) (k : ℕ) (hp : Finite {x // p x}) (pos : 0 < k)
    (bigger : Nat.card {x // p x} * k < Nat.card {x // q x}) :
    ∃ x, q x ∧ ¬p x := by
  by_contra! inc
  let f : {x // q x} → {x // p x} := fun x => ⟨x.val,inc _ x.property⟩
  have inj : Function.Injective f := fun _ _ eq => Subtype.ext (congrArg (fun z : {n // p n} => z.val) eq)
  have h := Nat.card_le_card_of_injective f inj
  exact (Nat.not_le_of_lt bigger) (h.trans (Nat.le_mul_of_pos_right _ pos))

theorem different (d : ℕ) {a : ℕ} (ha : 0 < a) :
    ∃ x, FalseClause (etaFamily (d+1)) (fun _ => True) a x ∧
      ¬FalseClause (family (d+1)) (fun _ => True) a x := by
  exact missing (FalseClause (family (d+1)) (fun _ => True) a)
    (FalseClause (etaFamily (d+1)) (fun _ => True) a) (cap a ^ (1024^(d+1)-6*(d+2)))
    (finite_answers _ _ _) (by unfold cap; positivity) (answer_gap d ha (fun _ => True))

#print axioms narrow
#print axioms answer_gap
#print axioms different
end Active173
