import Std

/-!
Note 170. Independent check of the list arithmetic and rule-membership condition
in FregeModP. This file makes no assumption about the syntax of a rule.
For a fixed choice of hypotheses, premises and conclusion, the first two
constructors of Infers are independent of F. The third asks for a matching
instance of a member of F. We abstract those tests as fixed and applicable.
-/

namespace RuleCopies
variable {R : Type}

def canInfer (fixed : Prop) (applicable : R → Prop) (F : List R) : Prop :=
  fixed ∨ ∃ r ∈ F, applicable r

def rankConstant (size : R → Nat) (F : List R) : Nat :=
  6 * ((F.map size).sum + 23) + 6

def copies (r : R) (F : List R) (k : Nat) := List.replicate (k + 1) r ++ F

theorem sameStep (fixed : Prop) (applicable : R → Prop)
    (r : R) (F : List R) (k : Nat) :
    canInfer fixed applicable (copies r F k) ↔ canInfer fixed applicable (r :: F) := by
  simp [canInfer, copies, List.mem_replicate]

theorem largerConstant (size : R → Nat) (r : R) (F : List R) (k : Nat) :
    rankConstant size (copies r F k) = rankConstant size (r :: F) + 6 * (k * size r) := by
  simp [rankConstant, copies, Nat.succ_mul]
  <;> omega

-- The identity rule x / x has one variable symbol in its premise and one in its conclusion.
example : rankConstant id (copies 2 [] 0) = 156 := by decide
example : rankConstant id (copies 2 [] 1023) = 12432 := by
  rw [largerConstant]
  decide

#print axioms sameStep
#print axioms largerConstant
end RuleCopies
