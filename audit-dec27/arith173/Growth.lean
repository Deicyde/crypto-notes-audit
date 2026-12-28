import Sizes
import Estimate
import Padding

/- The number of actual arithmetic triples divided by that of the
typed family grows without bound already at any fixed positive depth.
The threshold covers every positive a, including 1. -/
namespace ArithCheck173
open DepthHierarchy DepthHierarchy.Arithmetic.Provable

theorem ordinary (d : ℕ) {a : ℕ} (ha : 0 < a) :
    Nat.card (eta d a).Var ≤ Nat.card (eta d a).Clause ∧
    1 ≤ Nat.card (eta d a).Clause ∧
    Nat.card (eta d a).Clause ≤ cap a ^ (6*(d+1)) := by
  induction d with
  | zero =>
    change Nat.card (OP a).Var ≤ Nat.card (OP a).Clause ∧ 1 ≤ Nat.card (OP a).Clause ∧
      Nat.card (OP a).Clause ≤ cap a ^ 6
    rw [op_vars, op_clauses]
    exact ⟨(initial_bound ha).1,by omega,(initial_bound ha).2⟩
  | succ d ih =>
    obtain ⟨hu,ha',hk,big⟩ := bounds ha
    refine ⟨Trim173.var_le_clause (eta d a) a (Lift.rows a a) ha big,?_⟩
    change 1 ≤ Nat.card (Lift.Clause (eta d a) a (Lift.rows a a)) ∧
      Nat.card (Lift.Clause (eta d a) a (Lift.rows a a)) ≤ cap a ^ (6*(d+1+1))
    rw [lift_clauses]
    constructor
    · have : 1 ≤ Lift.rows a a * a := Nat.mul_pos (by exact Nat.succ_pos _) ha
      omega
    · refine (lift_bound ih.1 ih.2.1 ha' hk hu).trans ?_
      exact (Nat.mul_le_mul_right _ ih.2.2).trans_eq
        (by rw [← pow_add, Nat.mul_add 6 (d+1) 1, Nat.mul_one])

theorem arithmetic (d : ℕ) {a : ℕ} (ha : 0 < a) :
    cap a ^ (1024^(d+1)) < Nat.card (Triples (etaFamily (d+1)) a) := by
  have many : 2 ≤ 1024^(d+1) := le_trans (by omega : 2 ≤ 6*(d+2)+1012) (depth_margin d)
  have h : 8 ≤ 4^(1024^(d+1)) :=
    (by decide : 8 ≤ 4^2).trans (Nat.pow_le_pow_right (by decide) many)
  suffices cap a ^ (1024^(d+1)) ≤ (etaFamily d).bound a from
    (Nat.lt_succ_of_le this).trans_le (eta_count d ha)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 8)
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [← Nat.mul_pow,show 4 * cap a = 64 * a^2 by unfold cap;ring]
  exact eta_growth d a

theorem gap (d : ℕ) {a : ℕ} (ha : 0 < a) :
    Nat.card (eta (d+1) a).Clause * cap a ^ (1024^(d+1) - 6*(d+2)) <
      Nat.card (Triples (etaFamily (d+1)) a) := by
  have exponent : 6*(d+2) ≤ 1024^(d+1) := by have := depth_margin d; omega
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (ordinary (d+1) ha).2.2) ?_
  rw [← pow_add,Nat.add_sub_of_le exponent]
  exact arithmetic d ha

theorem paper_gap (d : ℕ) {a : ℕ} (ha : 0 < a) :
    Nat.card (Trim173.trimmedTimes a a (OP a) (d+1)).Clause *
      cap a ^ (1024^(d+1) - 6*(d+2)) < Nat.card (Triples (etaFamily (d+1)) a) :=
  lt_of_le_of_lt (Nat.mul_le_mul_right _ (Trim173.Retract.iter (OP a) a a (d+1)).counts.2)
    (gap d ha)

theorem one_point :
    Nat.card (Trim173.trimmedTimes 1 1 (OP 1) 1).Clause = 56760 ∧
    Nat.card (eta 1 1).Clause = 56760 ∧
    2^6000 < Nat.card (Triples (etaFamily 1) 1) := by
  have eq : Nat.card (Lift.Clause (OP 1) 1 (Lift.rows 1 1)) = 56760 := by
    rw [lift_clauses,op_vars,op_clauses]
    rfl
  exact ⟨eq,eq,first_count⟩

#print axioms ordinary
#print axioms arithmetic
#print axioms gap
#print axioms paper_gap
#print axioms one_point
end ArithCheck173
