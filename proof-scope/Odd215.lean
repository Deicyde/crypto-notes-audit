import Std

/- Integer arithmetic after the split-off and cut arguments of Odd215.md. -/
namespace Odd215

theorem cutBound (h a b L c d : Int) (small : h ≤ 2*a + 6)
    (size : 2 ≤ h) (a3 : 3 ≤ a) (bp : 0 < b) (dp : 0 ≤ d)
    (imbalance : 2*d ≤ h) (target : 2*a = b*L + 1)
    (parity : ∃ j : Int, a*d - b*c = 2*j)
    (cut : L*h*d ≤ 2*(h-1)*c) : a*d ≤ b*c := by
  apply Classical.byContradiction
  intro fail
  obtain ⟨j, hj⟩ := parity
  have gap : 2 ≤ a*d-b*c := by omega
  have x := Int.mul_le_mul_of_nonneg_left gap (show 0 ≤ 2*(h-1) by omega)
  have z := Int.mul_le_mul_of_nonneg_right (show h-2*a ≤ 6 by omega) dp
  have id : 2*(h-1)*(a*d-b*c) =
      (h-2*a)*d - b*(2*(h-1)*c-L*h*d) := by
    have eq := congrArg (fun i : Int => i*h*d) target
    grind
  have lower : 4*(h-1) ≤ (h-2*a)*d := by
    rw [id] at x
    have diff := Int.mul_nonneg (show 0 ≤ b by omega) (show 0 ≤ 2*(h-1)*c-L*h*d by omega)
    omega
  have h4 : h ≤ 4 := by omega
  have := Int.mul_nonpos_of_nonpos_of_nonneg (show h-2*a ≤ 0 by omega) dp
  omega

#print axioms cutBound
end Odd215

namespace Odd215

-- Cuts have the same parity as their directed imbalance.
theorem oddTargetGap (a b c d : Int) (ha : ∃ i : Int, a = 2*i+1)
    (hb : ∃ i : Int, b = 2*i+1) (par : ∃ i : Int, c-d = 2*i) :
    ∃ i : Int, a*d-b*c = 2*i := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  obtain ⟨z, hz⟩ := par
  exact ⟨x*d-y*c-z, by grind⟩

-- λ = 3 and h = 18, the extra case for the integral five-flow bound.
theorem fiveLast (c d : Int) (small : d ≤ 9) (nonneg : 0 ≤ d)
    (par : ∃ i : Int, c-d = 2*i) (cut : 3*18*d ≤ 2*(18-1)*c) : 5*d ≤ 3*c := by
  obtain ⟨_, _⟩ := par
  omega

-- Boundaries of the planar application, with k any positive integer.
theorem planarOrder (k n h : Int) (pos : 1 ≤ k)
    (many : 4*k+10 ≤ h) (cover : h*(4*k-1) ≤ 2*n-4) :
    8*k*k+18*k-3 ≤ n := by
  have t := Int.mul_le_mul_of_nonneg_right many (show 0 ≤ 4*k-1 by omega)
  grind

#print axioms oddTargetGap
#print axioms fiveLast
#print axioms planarOrder
end Odd215
