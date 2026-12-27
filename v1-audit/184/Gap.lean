import Std

/-!
Independent checks for Note 184. All finite probabilities can be multiplied
by one common positive denominator D. No divisibility assumptions are needed
for the three inequalities below. Variables are scaled masses, except D
itself. The protocol, decoding and degree lemmas remain external inputs.
-/
namespace Gap184

-- If the fair-bit sampler rejects at most 2^-51 of the time, the sum of
-- the eight exact conditional rejection rates is at most 2^-47.
theorem pullback (D p p' B : Nat)
    (small : 2^51 * p' ≤ D) (surjection : p ≤ 2*p') (mixture : B = 8*p) :
    2^47 * B ≤ D := by
  omega

-- c1 is measured twice in the first approximation. The two checks a,h
-- share one budget. This last fact is lost by bounding them separately.
theorem thresholds (D B c1 c2 c3 a h d1 d4 v eA eG rA rG : Nat)
    (budget : 2^47 * B ≤ D)
    (branches : c1+c2+c3+a+h+d1+d4+v = B)
    (first : eA ≤ 2*c1)
    (fourth : eG ≤ 20*(a+h))
    (degA : rA ≤ d1+11*eA)
    (degG : 7*rG ≤ 8*(d4+11*eG)) :
    2^39 * rA ≤ D ∧ 2^39 * rG ≤ D := by
  omega

-- The common error bound 20 B + 3D / 2^19 is used without rounding.
-- If the discrepancy is nonzero anywhere, the source spreading lemma
-- bounds its zero mass Z by D/2, contradicting the upper bound on E.
theorem contradiction (D B v E Z : Nat)
    (pos : 0 < D) (budget : 2^47 * B ≤ D) (last : v ≤ B)
    (upper : 2^19 * E ≤ 2^19 * v + 5 * (2^19 * (20*B) + 3*D))
    (partition : E + Z = D) (spread : 2*Z ≤ D) : False := by
  omega

-- The direct low-degree lemma takes r=3/2^21. In order these check
-- the lower field requirement for q>=2^21, evasion, the upper limit on r,
-- 2^-39 <= r^2 and 1-44r >= 7/8, all with denominators cleared.
theorem parameters :
    2^21 ≤ 3 * (2^21-1 : Nat) ∧ 5 * 2^21 ≤ 3 * 2^23 ∧
    3 * 2^9 * 11^3 ≤ 2^21 ∧ 2^42 ≤ 9 * 2^39 ∧ 8 * 44 * 3 ≤ 2^21 := by
  decide

-- The test passes the required degree threshold by inclusion-exclusion.
theorem degree_margin : 2 * (7^3 + 7*8^2) > 3 * 8^3 := by decide

-- For k=q-1, the exact rejection probability is
--   (2 - 1/k + u/2^r)/8,
-- where the vanishing branch fails on u of 2^r equally likely triples.
-- If this equals a/N, clearing denominators gives the premise below.
def represents (k r u a N : Nat) : Prop :=
  N * 2^r + k * (8*a*2^r) = k * (N * (2*2^r + u))

theorem odd_divisor {k r u a N : Nat} (odd : k % 2 = 1)
    (eq : represents k r u a N) : k ∣ N := by
  have cop : k.Coprime 2 := by
    show Nat.gcd k 2 = 1
    rw [Nat.gcd_comm, Nat.gcd_rec, odd, Nat.gcd_one_left]
  apply (cop.pow_right r).dvd_of_dvd_mul_right
  apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right k (8*a*2^r))).mpr
  exact ⟨N * (2*2^r + u), eq⟩

theorem impossible {k r u a m : Nat} (odd : k % 2 = 1) (large : 1 < k) :
    ¬ represents k r u a (2^m) := by
  have cop : k.Coprime 2 := by
    show Nat.gcd k 2 = 1
    rw [Nat.gcd_comm, Nat.gcd_rec, odd, Nat.gcd_one_left]
  intro eq
  have h := (cop.pow_right m).eq_one_of_dvd (odd_divisor odd eq)
  omega

#print axioms odd_divisor
#print axioms impossible
#print axioms pullback
#print axioms thresholds
#print axioms contradiction
#print axioms parameters
#print axioms degree_margin
end Gap184
