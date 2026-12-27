import Std

namespace Matching153

/-- Here d is one less than the number of colors and t is the size of B.T. -/
def K (d t : Nat) := (2*d+1)*t
def H (d t : Nat) := (5*d+1)*t
def core (d t q : Nat) := K d t * q^2
def edges (d t q : Nat) := H d t * q^2
def total (d t q n : Nat) := edges d t q + (n-core d t q)

def Fit (k n q : Nat) := k*q^2 ≤ n ∧ n < k*(q+1)^2

theorem next_square (k q : Nat) (hk : 0 < k) : k*q^2 < k*(q+1)^2 :=
  Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by omega) (by decide)) hk

theorem fits (k n : Nat) (hk : 0 < k) : ∃ q, Fit k n q := by
  induction n with
  | zero => exact ⟨0, by simp [Fit, hk]⟩
  | succ n ih =>
    obtain ⟨q,h₁,h₂⟩ := ih
    by_cases h : n+1 < k*(q+1)^2
    · exact ⟨q, by omega, h⟩
    · have := next_square k (q+1) hk
      exact ⟨q+1, by omega, by omega⟩

theorem core_size (d t q : Nat) :
    2*edges d t q + 3*t*q^2 = 5*core d t q ∧
    3*core d t q = edges d t q + (d+2)*t*q^2 ∧
    edges d t q = core d t q + 3*d*t*q^2 := by
  unfold edges H core K
  grind

theorem exact_unused (d t q N : Nat) (fitsCore : core d t q ≤ N / 3) :
    N - total d t q (N/3) = N%3 + 2*(N/3-core d t q) + (d+2)*t*q^2 ∧
    N ≤ 6*(N-total d t q (N/3)) ∧
    2*total d t q (N/3) ≤ 5*(N/3) := by
  have := core_size d t q
  unfold total
  omega

/-- E(n) jumps whenever the largest fitting square changes, skipping
    3 d t (2 q + 1) consecutive lengths. -/
theorem jump (d t q : Nat) (hd : 0 < d) (ht : 0 < t) :
    let n := core d t (q+1)
    Fit (K d t) (n-1) q ∧ Fit (K d t) n (q+1) ∧
    total d t (q+1) n = total d t q (n-1) + 1 + 3*d*t*(2*q+1) := by
  intro n
  have hk : 0 < K d t := Nat.mul_pos (by omega) ht
  have less : core d t q < n := next_square _ _ hk
  have more : n < core d t (q+1+1) := next_square _ _ hk
  have inc : 3*d*t*(q+1)^2 = 3*d*t*q^2 + 3*d*t*(2*q+1) := by grind
  have a := (core_size d t q).2.2
  have b := (core_size d t (q+1)).2.2
  change (core d t q ≤ n-1 ∧ n-1 < n) ∧ (n ≤ n ∧ n < core d t (q+1+1)) ∧ _
  unfold total
  omega

/-- Choose the largest core whose edge count leaves at least five places.
    The resulting replacement has 2l+1 path edges and b extra chords. -/
theorem exact_length (d t N : Nat) (hd : 0 < d) (ht : 0 < t) (big : H d t + 5 ≤ N) :
    ∃ q l b : Nat, 1 ≤ q ∧ Fit (H d t) (N-5) q ∧
      2 ≤ l ∧ b ≤ 1 ∧ N = edges d t q + 2*l + b ∧
      2*l+b < H d t*(2*q+1)+5 ∧ N < 12*core d t q := by
  have hH : 0 < H d t := Nat.mul_pos (by omega) ht
  obtain ⟨q,lo,hi⟩ := fits (H d t) (N-5) hH
  have hq : 1 ≤ q := by
    by_cases h : q = 0
    · subst q
      simp at hi
      omega
    · omega
  have inc : H d t*(q+1)^2 = edges d t q + H d t*(2*q+1) := by unfold edges; grind
  have next : H d t*(q+1)^2 ≤ 4*edges d t q := by
    have h := Nat.pow_le_pow_left (show q+1 ≤ 2*q by omega) 2
    exact Nat.le_trans (Nat.mul_le_mul_left (H d t) h)
      (Nat.le_of_eq (by unfold edges; grind))
  have ncore : 3 ≤ core d t q := by
    have a : 3 ≤ K d t := Nat.le_trans (by omega : 3 ≤ 2*d+1) (Nat.le_mul_of_pos_right _ ht)
    exact Nat.le_trans a (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq))
  have := (core_size d t q).1
  let r := N-edges d t q
  change edges d t q ≤ N-5 at lo
  exact ⟨q, r/2, r%2, hq, ⟨lo,hi⟩, by omega, by omega, by omega, by omega, by omega⟩

#print axioms fits
#print axioms core_size
#print axioms exact_unused
#print axioms jump
#print axioms exact_length
end Matching153
