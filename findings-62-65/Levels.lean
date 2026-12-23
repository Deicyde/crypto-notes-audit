import Std

/- Arithmetic for finding 63 in Note 196. The tuples have lengths
   t, r (the paper's t'), and t+j. The shortened length is r. -/
namespace Levels63

theorem ranges (n t j r k : Nat) (third : 3*t ≤ n) (pos : 0 < t)
    (add : 16*j ≤ t) (shorten : 2*r ≤ 2*t+j) (out : t < k) (visible : k ≤ r) :
    2*(t+j) ≤ n ∧ t < k ∧ t < r ∧ k ≤ t+j ∧ t < 4*k := by omega

theorem visible_share (n t k : Nat) (third : 3*t ≤ n) (pos : 0 < t)
    (visible : 40*k ≤ 41*t) :
    0 < n+1-2*k ∧ 38*(n+1-k) < 79*(n+1-2*k) := by omega

-- If R_k = C(r,k)/C(t,k)^2 then R_{k+1} ≤ (41/90) R_k.
theorem low_ratio (t r k : Nat) (step : 4*(k+1) ≤ t) (rmax : 40*r ≤ 41*t) :
    90*((r-k)*(k+1)) ≤ 41*((t-k)*(t-k)) := by
  have hk : 3*t ≤ 4*(t-k) := by omega
  have p := Nat.mul_le_mul (show 40*(r-k) ≤ 41*t by omega) step
  have q := Nat.mul_le_mul hk hk
  rw [Nat.mul_mul_mul_comm, show 41*t*t = 41*(t*t) by rw [Nat.mul_assoc]] at p
  rw [Nat.mul_mul_mul_comm, Nat.mul_mul_mul_comm 4] at q
  omega

-- Sum the numerator factors in reverse order by pairing the ends.
-- Each pair has sum 2*(t+j-k)+1-a, with a deleted coordinates.
theorem paired_ratio (t j r a k : Nat) (add : 16*j ≤ t) (half : j ≤ 2*a)
    (length : r+a = t+j) (out : t < k) (visible : k ≤ r) :
    32*(2*(t+j-k)+1-a) ≤ 3*(r+1) := by omega

-- Rational form after clearing denominators by a positive scale S.
-- L is the scaled log n, u the scaled gain, a the scaled deletion count.
theorem exponential_costs (S L u a : Nat) (pos : 0 < S) (large : S ≤ L)
    (past : 1000000*L ≤ u) (deleted : 3*u ≤ 80*(a+S)) :
    17*u + 2000*17*153*L < 4*153*a + 17*153*L ∧
    u + 100000*153*L < 3*153*a + 153*L := by omega

#print axioms ranges
#print axioms visible_share
#print axioms low_ratio
#print axioms paired_ratio
#print axioms exponential_costs
end Levels63
