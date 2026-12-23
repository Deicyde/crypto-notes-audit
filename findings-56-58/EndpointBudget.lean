import Std

/- Independent arithmetic for Note 216. A joint distribution of two
   endpoint colors has counts rr, rb, br, bb in order. The common
   denominator is a multiple of 10^12. Equal endpoint marginals are the
   sole symmetry hypothesis. The report gives the real-valued identity. -/
namespace EndpointBudget

/-- Twice (3/2 cut + bias), scaled by the total count. -/
def twiceCost (rr rb br total : Nat) : Nat :=
  3 * (rb + br) + ((2 * (rr + rb) - total) + (total - 2 * (rr + rb)))

/-- Identical one-end marginals make the mixed counts equal. -/
theorem pair_identity (rr rb br bb total : Nat)
    (mass : rr + rb + br + bb = total) (same : rr + rb = rr + br) :
    twiceCost rr rb br total = 3 * (rb + br) + ((rr - bb) + (bb - rr)) := by
  unfold twiceCost
  omega

/-- The two published pair bounds after deducting 10^-12 from each.
    Loss is the amount by which each lower bound is further weakened. -/
theorem pair_budget (rr rb br bb units loss : Nat)
    (mass : rr + rb + br + bb = 1000000000000 * units)
    (same : rr + rb = rr + br)
    (red : 459941799999 * units ≤ rr + loss)
    (blue : 459938599999 * units ≤ bb + loss) :
    twiceCost rr rb br (1000000000000 * units) ≤ 2 * (120181000003 * units + 3 * loss) := by
  rw [pair_identity rr rb br bb _ mass same]
  omega

/-- Losing six millionths per pair still leaves room for the graph-size
    correction, here conservatively bounded by 10^-7 per vertex. -/
theorem weakened_budget (rr rb br bb units error : Nat) (pos : 0 < units)
    (mass : rr + rb + br + bb = 1000000000000 * units)
    (same : rr + rb = rr + br)
    (red : 459935799999 * units ≤ rr)
    (blue : 459932599999 * units ≤ bb)
    (small : error ≤ 100000 * units) :
    twiceCost rr rb br (1000000000000 * units) + 2 * error < 2 * (120200000000 * units) := by
  have h := pair_budget rr rb br bb units (6000000 * units) mass same (by omega) (by omega)
  omega

#print axioms pair_identity
#print axioms pair_budget
#print axioms weakened_budget
end EndpointBudget
