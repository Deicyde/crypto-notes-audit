import Bisection.Run.RedRounds
import Bisection.Run.BlueRounds
import Bisection.Run.RedSegments
import Bisection.Run.BlueSegments
import Bisection.Run.Numbers

/- Extra checks against the full states generated from the original schedule.
   The packed value is in units of 2^(-40). -/
namespace Bisection.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem zero_start : state true 0 = [] := rfl

theorem red_one : digit (((state true 1).mass 5).rows.row 512) 144 = 8186470865 := by
  decide +kernel

theorem pinned_origin :
    digit ((pinnedTable true).rows.row 512) 144 =
      digit (((state true 1).mass 5).rows.row 512) 144 + 8 := by
  decide +kernel

-- Test each of the nine step counts in the actual segment schedule.
def arrives (i : Nat) : Bool :=
  let s := segment i
  Nat.repeat (advance s.a₀ s.a₁ s.a₂) s.rounds 0 == 1000000 &&
    s.a₀ ≤ 2000000 && s.a₁ ≤ 2000000 && s.a₂ ≤ 2000000

theorem schedule_ok : (List.range 9).all arrives = true := by decide +kernel
theorem round_count : 52 + ((List.range 9).map (fun i => (segment i).rounds)).sum = 238 := by
  decide +kernel

#print axioms zero_start
#print axioms red_one
#print axioms pinned_origin
#print axioms schedule_ok
#print axioms round_count
#print axioms red_rounds
#print axioms blue_rounds
#print axioms red_corners
#print axioms red_middles
#print axioms blue_corners
#print axioms blue_middles
#print axioms redLast_eq
#print axioms one_red
#print axioms both_red
#print axioms blueLast_eq
#print axioms one_blue
#print axioms both_blue
end Bisection.Certificate
