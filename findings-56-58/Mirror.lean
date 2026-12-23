import Bisection.Run.Final

namespace Bisection.Certificate
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem blue_start : state false 0 = [] := rfl
theorem blue_one : digit (((state false 1).mass 5).rows.row 384) 208 = 8186470865 := by
  decide +kernel
theorem blue_pin :
    digit ((pinnedTable false).rows.row 384) 208 =
      digit (((state false 1).mass 5).rows.row 384) 208 + 8 := by
  decide +kernel

#print axioms blue_start
#print axioms blue_one
#print axioms blue_pin
end Bisection.Certificate
