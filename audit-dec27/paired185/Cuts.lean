import Slices

namespace Paired185

/-- Integer counts, all in a common probability or normalized cost scale N. -/
structure Side (N : Nat) where
  reject : Nat
  noise : Nat
  invalid : Nat
  error : Nat
  excess : Nat
  penalty : 25*reject + 5120*noise + 256*invalid ≤ 51200*excess
  ceiling : 2^64 * excess < N
  refined : 4*error ≤ 5*(8*reject)

variable {N : Nat}

theorem decoded_range (P : Side N) : 2^53*P.reject < N := by
  have := P.penalty
  have := P.ceiling
  omega

theorem losses (P : Side N) :
    P.error + P.invalid + 8*P.noise ≤ 20480*P.excess := by
  have := P.penalty
  have := P.refined
  omega

/-- If errors are measured in one coordinate, a matching whole
symbol still forces that coordinate to match. -/
theorem coordinate {X : Type} [DecidableEq X] (f g : Fin 4 → X) (i : Fin 4)
    (u v : X) (matchSymbol : f = g) :
    1 ≤ (decide (u = v)).toNat + (decide (f i ≠ u)).toNat + (decide (g i ≠ v)).toNat := by
  subst g
  by_cases h : f i = u
  · by_cases k : f i = v
    · simp [h.symm.trans k, k]
    · simp [k]
  · simp [h] <;> omega

/-- One bad-coordinate probability is enough to control the coincidence
of whole symbols. Each table can introduce its own errors. -/
theorem overlap_bound (P L : Side N) (q agree baseline : Nat)
    (size : 2^182 ≤ q) (identities : q*baseline ≤ 19*N)
    (transfer : agree ≤ baseline + P.error + L.error) :
    2^182 * agree ≤ 19*N + 2^182 * (P.error + L.error) := by
  have := Nat.mul_le_mul_right baseline size
  omega

/-- The sign ratio of two characters changes sign under a separating
translation. Exactly one of the paired sign comparisons disagrees. -/
theorem paired (a b x y : Bool) (flip : (x != y) = !(a != b)) :
    (a != b).toNat + (x != y).toNat = 1 := by
  rw [flip]
  cases (a != b) <;> decide

/-- The fraction of variables on which the orientations differ
is strictly greater than 1/2 - 2^(-49), even after either side swap. -/
theorem far (P L : Side N) (q agree baseline opposite : Nat)
    (size : 2^182 ≤ q) (identities : q*baseline ≤ 19*N)
    (transfer : agree ≤ baseline + P.error + L.error)
    (characters : N ≤ 2*opposite + agree + P.invalid + L.invalid + 8*(P.noise + L.noise)) :
    2^48 * N < 2^49 * opposite + N := by
  have := overlap_bound P L q agree baseline size identities transfer
  have := losses P
  have := losses L
  have := P.ceiling
  have := L.ceiling
  omega

theorem two_sided (opposite : Nat)
    (le : opposite ≤ N)
    (lo : 2^48*N < 2^49*opposite + N)
    (hi : 2^48*N < 2^49*(N-opposite) + N) :
    (2^48-1)*N < 2^49*opposite ∧ 2^49*opposite < (2^48+1)*N := by omega

/-- Replacing the table used by the second vanishing check reads only
the symbol at the starting point and the one at the shifted point. -/
theorem replace_two {X Y : Type} (f g : X → Y) (x y : X) (p : Y → Y → Prop)
    (fails : ¬p (f x) (f y)) : ¬p (g x) (g y) ∨ f x ≠ g x ∨ f y ≠ g y := by
  by_cases a : f x = g x
  · by_cases b : f y = g y
    · left
      rwa [a,b] at fails
    · exact .inr (.inr b)
  · exact .inr (.inl a)

/-- General tradeoff. No ceiling or common decoder is required.
d and b are the sums of noise and invalid fractions, respectively. -/
theorem trade (r s e f d b delta hits h : Nat)
    (penalty : 25*(r+s)+5120*d+256*b ≤ 51200*(e+f))
    (symbols : delta ≤ b + 2*h + 8*d)
    (coverage : N ≤ 8*(r+s) + 2*delta + hits) :
    N ≤ 16384*(e+f) + 4*h + hits := by omega

theorem rate (ell hits : Nat) (pos : 0 < N) (large : 2^91 ≤ ell)
    (incidence : ell^2*hits ≤ (2*ell+13)*N) :
    2^89 * hits < N := by
  have t := Nat.mul_le_mul_right ell large
  have h : (2*ell+13)*2^89 < ell^2 := by
    rw [Nat.pow_two]
    omega
  have g := Nat.mul_lt_mul_of_pos_right h pos
  have r := Nat.mul_le_mul_left (2^89) incidence
  apply Nat.lt_of_mul_lt_mul_left (a := ell^2)
  rw [Nat.mul_left_comm]
  rw [Nat.mul_right_comm _ _ N, Nat.mul_comm _ (2^89)] at g
  exact Nat.lt_of_le_of_lt r g

theorem trade_cost (r s e f d b delta hits h ell : Nat)
    (penalty : 25*(r+s)+5120*d+256*b ≤ 51200*(e+f))
    (symbols : delta ≤ b + 2*h + 8*d)
    (coverage : N ≤ 8*(r+s) + 2*delta + hits)
    (pos : 0 < N) (large : 2^91 ≤ ell)
    (incidence : ell^2*hits ≤ (2*ell+13)*N) :
    (2^89-1)*N < 2^89*(16384*(e+f) + 4*h) := by
  have := trade r s e f d b delta hits h penalty symbols coverage
  have := rate ell hits pos large incidence
  omega

#print axioms decoded_range
#print axioms losses
#print axioms coordinate
#print axioms overlap_bound
#print axioms paired
#print axioms far
#print axioms two_sided
#print axioms replace_two
#print axioms trade
#print axioms rate
#print axioms trade_cost
end Paired185
