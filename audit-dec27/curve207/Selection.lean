import Std

/- Projection and disagreement bounds used in the finite cutoff argument. -/
namespace Audit207
open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R]
  [OrderedRing R]

theorem near_sector {c energy eps eta loss : R} (large : c - 2*eps ≤ energy)
    (sector : energy ≤ c - loss + eta) (small : 2*eps + eta < loss) : False := by
  grind

theorem no_disagreement {c energy eps eta prob sep margin : R}
    (large : c - 2*eps ≤ energy) (project : energy ≤ c + eta - 2*prob*margin)
    (small : 2*eps + eta < 2*sep*margin) (gap : prob = 0 ∨ sep ≤ prob)
    (h : 0 ≤ margin) : prob = 0 := by
  rcases gap with done | hg
  · exact done
  · have hd : 0 ≤ prob-sep := by grind
    have := OrderedRing.mul_nonneg hd h
    grind

theorem modulus_eight {eps eta : R} (h : 2*eps ≤ 1/512) (h' : eta ≤ 1/2048) :
    2*eps + eta < 1/400 ∧
    (1:R)/400 < 2 * (1/2) * (3/32)^2 ∧
    (1:R)/400 < 2 * (1/128) * (3/16) := by
  grind

theorem geometric (n : Nat) (hn : 13 ≤ n) : 3 * 2048 ≤ 2^n := by
  have hh : 2^13 ≤ 2^n := Nat.pow_le_pow_right (by decide) hn
  omega

#print axioms near_sector
#print axioms no_disagreement
#print axioms modulus_eight
#print axioms geometric
end Audit207
