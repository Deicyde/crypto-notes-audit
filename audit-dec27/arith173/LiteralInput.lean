import Join
import Exact
import Fixed

namespace ArithCheck173
open Complexity DepthHierarchy DepthHierarchy.Arithmetic DepthHierarchy.Arithmetic.Provable

variable {P Q : Arithmetic.Formula 2} {d a b k : ℕ} {unsat : Arithmetic.Formula 1}

theorem back_fixed (h : Realization d P unsat) (S : SectionOf (etaFamily d) a (eta d a))
    (r : Fixed (eta d a) Q k b) : FixedP P a Q k b := by
  obtain ⟨R,hb⟩ := r
  refine ⟨toProblem S.E (fun α => h.overNat α a) R,fun α => ?_⟩
  change R.input.eval (α ∘ S.E.var) = b
  rw [hb]
  rfl

theorem fixed_equivalence (h : Realization d P unsat) (ha : a ≠ 0)
    (Q : Arithmetic.Formula 2) (k b : ℕ) :
    (FixedP P a Q k b ↔ Fixed (eta d a) Q k b) ∧
    (FixedP P a Q k b ↔ Fixed (trimmedEta d a) Q k b) ∧
    (FixedP P a Q k b ↔ Fixed (coded (etaFamily d) a) Q k b) := by
  have : NeZero a := ⟨ha⟩
  obtain ⟨S⟩ := full a d
  have eq : FixedP P a Q k b ↔ Fixed (eta d a) Q k b :=
    ⟨FixedP.toEta h.problem ha,back_fixed h S⟩
  obtain ⟨⟨f⟩,⟨g⟩⟩ := both d a
  exact ⟨eq,eq.trans ⟨Fixed.map f,Fixed.map g⟩,
    eq.trans ⟨Fixed.map S.retract.incl,Fixed.map S.retract.proj⟩⟩

#print axioms back_fixed
#print axioms fixed_equivalence
end ArithCheck173
