import Bisection.Run.Segments
namespace Bisection.Certificate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def capped (c : Bool) : Bool :=
  exceeds (List.replicate 11 densityTable) (finalState c) (finalState c) 0

theorem low_cap : capped true = true ∧ capped false = true := by decide +kernel
#print axioms low_cap
end Bisection.Certificate
