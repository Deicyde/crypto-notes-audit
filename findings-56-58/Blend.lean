import Std

/- Finding 58, the signed extrapolation used between saved states.
   Scale each affine expression by a common denominator. Treat its
   intercept and slope as signed integers. A tail and the total have
   different slopes. Only the actual blend must be nonnegative. -/
namespace SegmentCheck

theorem affine_bound (p slope t s bound : Int)
    (ht : 0 ≤ t) (h : t ≤ s)
    (left : p ≤ bound) (right : p + s * slope ≤ bound) :
    p + t * slope ≤ bound := by
  by_cases sign : 0 ≤ slope
  · have le := Int.mul_le_mul_of_nonneg_right h sign
    omega
  · have le := Int.mul_le_mul_of_nonneg_left (show slope ≤ 0 by omega) ht
    rw [Int.mul_zero] at le
    omega

/-- Cap the actual tail using its actual total. The extrapolated tail
    is allowed to exceed the extrapolated total. -/
theorem capped_tail (p dp total dt t s raw cap : Int)
    (ht : 0 ≤ t) (h : t ≤ s)
    (p0 : p ≤ raw) (ps : p + s * dp ≤ raw)
    (d0 : total ≤ cap) (ds : total + s * dt ≤ cap)
    (actual : p + t * dp ≤ total + t * dt) :
    p + t * dp ≤ min cap raw := by
  have tail_bound := affine_bound p dp t s raw ht h p0 ps
  have total_bound := affine_bound total dt t s cap ht h d0 ds
  omega

-- At t = 1 the tail equals the total. At s = 2 the lower entry is
-- negative, so imposing the cap directly on the extrapolated tail fails.
theorem signed_example :
    (0 : Int) + 1 * 3 ≤ 3 ∧ 0 + 2 * 3 > (3 : Int) ∧
    0 + 1 * 3 ≤ min (3 : Int) 6 := by decide

#print axioms affine_bound
#print axioms capped_tail
#print axioms signed_example
end SegmentCheck
