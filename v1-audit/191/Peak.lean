import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

namespace Peak

/-- The contribution of any horizontal mark before the last one is a
multiple of P after clearing to the common power P^(56*H). -/
theorem earlier (P : ℕ) (H : ℕ) (l : List ℕ) (h : ∀ n ∈ l, n < H) :
    P ∣ (l.map (fun n => 16 * P^(56*H - 56*n))).sum := by
  induction l with
  | nil => exact dvd_zero P
  | cons n ns ih =>
    have lt := h n (by simp)
    have single : P ∣ P^(56*H - 56*n) := dvd_pow_self _ (by omega)
    simpa only [List.map_cons, List.sum_cons] using
      Nat.dvd_add (dvd_mul_of_dvd_right single 16) (ih (fun i hi => h i (by simp [hi])))

/-- B^N divides P^(32*N). The extra P survives for 1 ≤ N ≤ H. -/
theorem vertical (B P N H : ℕ) (h : B ∣ P^32) (hN : 0 < N) (le : N ≤ H) :
    ∃ z : ℕ, P^(56*H) = B^N * (P*z) := by
  have part : B^N ∣ P^(32*N) := by rw [pow_mul]; exact pow_dvd_pow_of_dvd h N
  obtain ⟨r,hr⟩ := part
  refine ⟨r * P^(56*H - (32*N+1)), ?_⟩
  calc
    P^(56*H) = P^(32*N) * P * P^(56*H - (32*N+1)) := by
      rw [← pow_succ, ← pow_add, show 32*N + 1 + (56*H - (32*N+1)) = 56*H by omega]
    _ = _ := by rw [hr]; ring

/-- Clearing a fraction by a positive integer is a divisibility test.
Here P is the product of the four odd primes and c the leading digit. -/
theorem least (P d c z k : ℕ) (hc : Nat.Coprime P c) :
    P^d ∣ k * (c + P*z) ↔ P^d ∣ k := by
  have h : Nat.Coprime P (c + P*z) := (Nat.coprime_add_mul_left_right ..).2 hc
  exact ⟨(h.pow_left d).dvd_of_dvd_mul_right, fun hk => dvd_mul_of_dvd_left hk _⟩

theorem origin (P H z k : ℕ) (hp : Nat.Coprime P 2) :
    P^(56*H - 5) ∣ k * (4 * (16 + P*z)) ↔ P^(56*H - 5) ∣ k := by
  rw [show 4 * (16 + P*z) = 2^6 + P*(4*z) by ring]
  exact least _ _ _ _ _ (hp.pow_right 6)

/-- The sweep ends at horizontal coordinate 7N. If its furthest mark
was at 7H and it overshoots by j, the return requires 7(H-N)+j letters. -/
theorem return_count (N H j f : ℕ) (h : 7*H+j = 7*N+f) (le : N ≤ H) :
    f = 7*(H-N)+j := by omega

theorem scale (A B t H N j : ℕ) :
    2 * B^(t+1) * 2 * 2 * A^(7*(H-N)+j) =
      8 * (B^(t+1) * A^(7*(H-N))) * A^j := by rw [pow_add]; ring

/-- The denominator D bounds the number of operations t, because the
positive heights before those operations are strictly increasing. -/
theorem steps (P H t : ℕ) (hp : 1 < P) (ht : 0 < t) (le : t ≤ H) :
    t < P^(56*H - 5) := by
  have large : t ≤ 56*H - 5 := by omega
  exact lt_of_le_of_lt large (Nat.lt_pow_self hp)

/-- At the down-to-right boundary, a matrix multiplier has to clear
the register on an integral input and the linear coefficient. -/
theorem joint (P d c r k : ℕ) (odd : Nat.Coprime P 2) (hc : Nat.Coprime P c)
    (lower : r ∣ P^d) :
    (P^d ∣ k*c ∧ 2*r ∣ k) ↔ 2*P^d ∣ k := by
  constructor
  · rintro ⟨h,g⟩
    exact (odd.symm.pow_right d).mul_dvd_of_dvd_of_dvd
      (dvd_trans (Nat.dvd_mul_right _ _) g) ((hc.pow_left d).dvd_of_dvd_mul_right h)
  · intro h
    have a : P^d ∣ k := dvd_trans (Nat.dvd_mul_left _ _) h
    exact ⟨dvd_mul_of_dvd_left a _, dvd_trans (Nat.mul_dvd_mul_left _ lower) h⟩

/-- No word in the geometric family has a smaller scalar than its first word. -/
theorem minimum_scalar (A s j : ℕ) (hA : 1 < A) (hs : 0 < s) :
    s ≤ s*A^j ∧ (s*A^j = s ↔ j = 0) := by
  cases j with
  | zero => simp
  | succ i =>
    have big : 1 < A^(i+1) := lt_of_lt_of_le hA (Nat.le_self_pow (by omega) _)
    have h : s < s * A^(i+1) := by simpa using Nat.mul_lt_mul_of_pos_left big hs
    exact ⟨h.le, iff_of_false (ne_of_gt h) (by omega)⟩

#print axioms earlier
#print axioms vertical
#print axioms least
#print axioms origin
#print axioms return_count
#print axioms scale
#print axioms steps
#print axioms joint
#print axioms minimum_scalar

end Peak
