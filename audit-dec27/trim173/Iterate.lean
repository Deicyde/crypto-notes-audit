import Functor
import Trim

namespace Trim173
open DepthHierarchy

def trimmedTimes (q M : ℕ) (A : ThreeCNF) : ℕ → ThreeCNF
  | 0 => A
  | d+1 => trimmed q M (trimmedTimes q M A d)

/-- The same ordered, three-literal formulas with the inactive tags
removed at every stage, including all inner lifts. -/
def paper (d k n : ℕ) : ThreeCNF :=
  let h := 8 * n
  let D := k * h
  trimmed k (2 ^ 14 * k) (trimmedTimes (D * h) (2 ^ 14 * D) (OP (D * h)) d)

theorem step {A B : ThreeCNF} (h : Both A B) (q M : ℕ) :
    Both (lift q M A) (trimmed q M B) :=
  (h.liftMap q M).trans (trim_both q M B)

theorem repeated (q M : ℕ) (A : ThreeCNF) (d : ℕ) :
    Both (liftTimes q M A d) (trimmedTimes q M A d) := by
  induction d with
  | zero => exact Both.refl A
  | succ d ih => exact step ih q M

theorem separating_both (d k n : ℕ) :
    Both (separating d k n) (paper d k n) := by
  unfold separating paper
  exact step (repeated _ _ _ _) _ _

theorem eta_both (d a : ℕ) :
    Both (eta d a) (trimmedTimes a a (OP a) d) :=
  repeated a a (OP a) d

#print axioms step
#print axioms repeated
#print axioms separating_both
#print axioms eta_both
end Trim173
