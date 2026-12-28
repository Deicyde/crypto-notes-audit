import Algebra

namespace Product191

/-- Phase-zero actions on the first coordinate divided by the phase scale. -/
def run (s : Nat) : List (Nat × Nat) → Nat
  | [] => s
  | (q,m)::tail => run (q*s+m) tail

theorem odd_run (xs : List (Nat × Nat)) (s : Nat) (odd : s%2=1)
    (letters : ∀ e ∈ xs, e.1%2=1 ∧ e.2%2=0) : run s xs % 2 = 1 := by
  induction xs generalizing s with
  | nil => exact odd
  | cons x xs ih =>
    obtain ⟨q,m⟩ := x
    obtain ⟨⟨a,b'⟩,rest⟩ := List.forall_mem_cons.mp letters
    apply ih _ _ rest
    change q%2=1 at a
    change m%2=0 at b'
    rw [Nat.add_mod, Nat.mul_mod, a, b', odd]

theorem increasing (xs : List (Nat × Nat)) (s t : Nat) (lt : s < t)
    (letters : ∀ e ∈ xs, 0 < e.1) : run s xs < run t xs := by
  induction xs generalizing s t with
  | nil => exact lt
  | cons x xs ih =>
    obtain ⟨q,m⟩ := x
    obtain ⟨pos,rest⟩ := List.forall_mem_cons.mp letters
    exact ih _ _ (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left lt pos) _) rest

/-- The last exit contributes exactly 16 modulo every chosen prime. -/
theorem last_exit (p q s : Nat) (big : 16 < p) (factor : p ∣ q) :
    ¬p ∣ q*s+16 := by
  have a : p ∣ q*s := Nat.dvd_trans factor (Nat.dvd_mul_right _ _)
  intro h
  exact Nat.not_le_of_lt big (Nat.le_of_dvd (by decide) ((Nat.dvd_add_iff_right a).mpr h))

/-- Isolate the exact exponent e, after factoring out the other primes. -/
theorem exact_power (p e h : Nat) (pos : 0 < p) (unit : ¬p ∣ h) :
    p^e ∣ p^e*h ∧ ¬p^(e+1) ∣ p^e*h := by
  rw [Nat.pow_succ, Nat.mul_dvd_mul_iff_left (Nat.pow_pos pos)]
  exact ⟨Nat.dvd_mul_right _ _, unit⟩

theorem opposite_slopes (x N : Int) (pos : 0 < N) (one : 8*(x-N)=8)
    (two : 8*(x-2*N)=16) : False := by omega

/-- The affine product maps the test vector to the same vector as the
    chosen target. q is the product of the step multipliers, h the
    accumulated weighted marks, and y = 17*q + h. -/
theorem same_vector (K J q h : Int) :
    act (mul (U 1) ⟨J*q,J*K*h,0,K⟩) (17*K) 1 =
    act (mul (U 1) ⟨J*(17*q+h),-16*J*K*(17*q+h),0,K⟩) (17*K) 1 := by
  simp only [act, mul, U, Prod.mk.injEq]
  grind

end Product191

#print axioms Product191.odd_run
#print axioms Product191.increasing
#print axioms Product191.last_exit
#print axioms Product191.exact_power
#print axioms Product191.opposite_slopes
#print axioms Product191.same_vector
