import Std

/-! A finite counting check for ordinary list decoding in Note 202.
All divisions of cardinalities below have been cleared. -/

namespace Rounding

/-- Ordered choices of distinct elements. -/
def choices (x : Nat) : Nat → Nat
  | 0 => 1
  | r+1 => choices x r * (x-r)

theorem at_most (x t : Nat) : choices x t ≤ x ^ t := by
  induction t with
  | zero => exact Nat.le_refl 1
  | succ r ih =>
    rw [choices, Nat.pow_succ]
    exact Nat.mul_le_mul ih (Nat.sub_le ..)

/-- The chance that all t words land in a fixed ball of size B can
only decrease when sampling without replacement. -/
theorem without_replacement {B N : Nat} (h : B ≤ N) (t : Nat) :
    choices B t * N ^ t ≤ choices N t * B ^ t := by
  induction t with
  | zero => exact Nat.le_refl 1
  | succ r ih =>
    have one : (B-r) * N ≤ (N-r) * B := by
      rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm B N]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left r h) _
    rw [choices, choices, Nat.pow_succ, Nat.pow_succ]
    calc
      _ = choices B r * N ^ r * ((B-r)*N) := by ac_rfl
      _ ≤ choices N r * B ^ r * ((N-r)*B) := Nat.mul_le_mul ih one
      _ = _ := by ac_rfl

/-- The number of centers is N. M is the number of messages.
For a given center, B bounds its ball volume. The two numerical
conditions suffice to bound the union over ordered message tuples. -/
theorem union_count {a t M B N : Nat} (pos : 0 < N) (le : B ≤ N)
    (balance : a*M*B ≤ N) (centers : a*N = a^t) :
    a * (N * choices M t * choices B t) ≤ choices N t := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos pos (n := t))
  calc
    _ = a*N * choices M t * (choices B t * N^t) := by ac_rfl
    _ ≤ a*N * M^t * (choices N t * B^t) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (at_most ..)) (without_replacement le t)
    _ = choices N t * (a*M*B)^t := by rw [centers, Nat.mul_pow, Nat.mul_pow]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left balance t)

/-- In general h = ceil(εn) and d = k-h. The alphabet has b bits
per symbol. Its size pays for h positions in one tuple. -/
theorem scale (d h b : Nat) (enough : 2*(2*(d+h)) ≤ b*h) :
    let n := 2*(d+h)
    let a := 2^n
    let q := 2^b
    let M := q^(d+h)
    let N := q^n
    let B := a*q^d
    let t := b+1
    a * (N * choices M t * choices B t) ≤ choices N t := by
  intro n a q M N B t
  have hq : 0 < q := Nat.pow_pos (by decide)
  have ha : 0 < a := Nat.pow_pos (by decide)
  have hm : 0 < M := Nat.pow_pos hq
  have room : a*a ≤ q^h := by
    unfold a q
    rw [← Nat.pow_mul, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (show n + n ≤ b*h by unfold n; omega)
  have bal : a*M*B ≤ N := by
    calc
      _ = M * (q^d * (a*a)) := by unfold B; ac_rfl
      _ ≤ M * (q^d * q^h) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ room)
      _ = N := by unfold M N n; rw [← Nat.pow_add, Nat.mul_comm 2, Nat.pow_mul, Nat.pow_two]
  refine union_count (N := N) (Nat.pow_pos hq) ?_ bal ?_
  · exact Nat.le_trans (Nat.le_mul_of_pos_left B (Nat.mul_pos ha hm)) bal
  · unfold N q t a
    rw [← Nat.pow_mul, Nat.mul_comm b n, Nat.pow_mul 2 n b]
    exact Nat.pow_succ'.symm

/-- Ordered t-tuples exist whenever there are at least
t words. -/
theorem denominator {N t : Nat} (enough : t ≤ N) : 0 < choices N t := by
  induction t with
  | zero => exact Nat.zero_lt_one
  | succ r ih =>
    rw [choices]
    exact Nat.mul_pos (ih (by omega)) (by omega)

theorem misses_some {a N t M B : Nat} (enough : t ≤ N) (two : 2 ≤ a)
    (bound : a * (N * choices M t * choices B t) ≤ choices N t) :
    N * choices M t * choices B t < choices N t := by
  have := Nat.le_trans (Nat.mul_le_mul_right _ two) bound
  have := denominator enough
  omega

/-- Write n = 2k, k = d+1, q = (2^n)^2. -/
theorem parameters (d : Nat) :
    let n := 2*(d+1)
    let a := 2^n
    let q := a^2
    let M := q^(d+1)
    let N := q^n
    let B := a*q^d
    let t := 2*n+1
    a * (N * choices M t * choices B t) ≤ choices N t := by
  intro n a q M N B t
  have ha : 0 < a := Nat.pow_pos (by decide)
  have hq : 0 < q := Nat.pow_pos ha
  have hm : 0 < M := Nat.pow_pos hq
  have bal : a*M*B = N := by
    calc
      _ = M * (a^2 * q^d) := by unfold B; rw [Nat.pow_two]; ac_rfl
      _ = M * M := by rw [show a^2 * q^d = M from Nat.pow_succ'.symm]
      _ = N := by unfold N n M; rw [Nat.mul_comm 2, Nat.pow_mul, Nat.pow_two]
  refine union_count (N := N) (Nat.pow_pos hq) ?_ (Nat.le_of_eq bal) ?_
  · rw [← bal]
    exact Nat.le_mul_of_pos_left B (Nat.mul_pos ha hm)
  · unfold N q t
    rw [← Nat.pow_mul, show a^(2*n+1) = a*a^(2*n) from Nat.pow_succ']

/-- At rate 1/2 and gap 1/n², a word of integer distance j is in
the ball exactly through distance k-1. Multiply the inequality by 2n². -/
theorem same_radius (k j : Nat) :
    let n := 2*k
    2*n*j + 2 ≤ n*n ↔ j < k := by
  intro n
  rw [show n*n = 2*n*k by unfold n; ac_rfl]
  constructor
  · intro inside
    by_cases small : j < k
    · exact small
    · have := Nat.mul_le_mul_left (2*n) (Nat.le_of_not_gt small)
      omega
  · intro small
    have := Nat.mul_le_mul_left (2*n) (show j+1 ≤ k from small)
    rw [Nat.mul_add, Nat.mul_one] at this
    unfold n at *
    omega

/-- When n ≥ 10 both proposed uniform lower bounds would be
strictly greater than 2n. The second is half the first. -/
theorem strict_gap (n : Nat) (large : 10 ≤ n) :
    4*(2*n)+2 < n*n ∧ 2*(2*n)+2 < n*n := by
  have := Nat.mul_le_mul_right n large
  omega

#print axioms at_most
#print axioms without_replacement
#print axioms union_count
#print axioms scale
#print axioms denominator
#print axioms misses_some
#print axioms parameters
#print axioms same_radius
#print axioms strict_gap
end Rounding
