import Std

namespace Tables184

-- A trial uses a common base point, its translate, and three fresh
-- consistency samples. BadP records the union of four failure events.
structure Trial where
  hit : Bool
  badP : Bool
  badL : Bool
  base : Bool
  shifted : Bool
  cover : badP = false → badL = false → base = false → shifted = false → hit = true

def count (f : Trial → Bool) (xs : List Trial) : Nat :=
  (xs.map fun t => (f t).toNat).sum

theorem union_bound (xs : List Trial) :
    xs.length ≤ count Trial.hit xs + count Trial.badP xs + count Trial.badL xs +
      count Trial.base xs + count Trial.shifted xs := by
  induction xs with
  | nil => simp [count]
  | cons t xs ih =>
    have one : 1 ≤ t.hit.toNat + t.badP.toNat + t.badL.toNat +
        t.base.toNat + t.shifted.toNat := by
      rcases t with ⟨h,p,l,b,s,link⟩
      cases p <;> cases l <;> cases b <;> cases s <;> simp_all <;> omega
    simp only [List.length_cons, count, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- With two good proofs one per verifier, the probability of a symbol
mismatch exceeds 0.49999988 even without using the two decoders. -/
theorem coarse (xs : List Trial)
    (rare : 2^42 * count Trial.hit xs < (2^20+1)*xs.length)
    (paper : 2^49 * count Trial.badP xs ≤ xs.length)
    (formal : 2^49 * count Trial.badL xs ≤ xs.length)
    (uniform : count Trial.shifted xs = count Trial.base xs) :
    49999988*xs.length < 100000000 * count Trial.base xs := by
  have h := union_bound xs
  omega

/-- Either both decoded pairs agree and there are up to eight error
events, or one decoded coordinate separates with at most 19/q loss
and two error events. All counts use the same uniform sample space. -/
theorem distance (N D eps loss : Nat)
    (coarse_bound : 49999988*N < 100000000*D)
    (decode : 2^17*eps ≤ N) (spread : 2^46*loss ≤ 19*N)
    (cases_decoded : D ≤ 8*eps ∨ N ≤ D + loss + 2*eps) :
    62499*N < 62500*D := by
  omega

#print axioms union_bound
#print axioms coarse
#print axioms distance
end Tables184
