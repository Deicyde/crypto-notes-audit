import Std

/- A length-only model tests the order of quantifiers. The predicates below
   do not assert the existence of a language with that circuit profile. -/
namespace Intervals156.Lengths

def scale : Nat → Nat
  | 0 => 2
  | j+1 => scale j * scale j

def cheap (n : Nat) : Prop := ∃ i, n = 2 * scale i
def difficult (m : Nat) : Prop := ∃ j, m = scale j

theorem grows (j : Nat) : j+2 ≤ scale j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    rw [scale]
    have d := Nat.mul_le_mul_right (scale j) (show 2 ≤ scale j by omega)
    omega

theorem increasing {i j : Nat} (h : i ≤ j) : scale i ≤ scale j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact Nat.le_refl _
  | succ j ih =>
    by_cases e : i = j+1
    · exact Nat.le_of_eq (congrArg scale e)
    have := grows j
    rw [scale]
    exact Nat.le_trans (ih (by omega)) (Nat.le_mul_of_pos_left _ (by omega))

theorem powers (j t : Nat) : scale (j+t) = scale j ^ (2^t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.add_succ, scale, ih, Nat.pow_succ 2, Nat.pow_mul, Nat.pow_two]

theorem no_late_success : ∀ M, ∃ m, M ≤ m ∧ difficult m :=
  fun M => ⟨scale M, by have := grows M; omega, M, rfl⟩

theorem bounded_hit (x j : Nat) (hx : 2 ≤ x) (reach : x ≤ 2 * scale j) :
    ∃ n, x ≤ n ∧ n ≤ x^2 ∧ cheap n := by
  induction j with
  | zero =>
    have cap := Nat.pow_le_pow_left hx 2
    exact ⟨4,reach,cap,0,rfl⟩
  | succ j ih =>
    by_cases le : x ≤ 2 * scale j
    · exact ih le
    have sq := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_of_not_ge le)) 2
    rw [Nat.mul_pow, Nat.pow_two (scale j)] at sq
    refine ⟨_,reach,?_,j+1,rfl⟩
    rw [scale]
    omega

theorem hits_each_square (x : Nat) (hx : 2 ≤ x) : ∃ n, x ≤ n ∧ n ≤ x^2 ∧ cheap n :=
  bounded_hit x x hx (by have := grows x; omega)

theorem between {j n : Nat} (lo : 2*scale j < n) (hi : n < 2*scale (j+1)) : ¬cheap n := by
  rintro ⟨i,rfl⟩
  by_cases h : i ≤ j
  · have := increasing h
    omega
  · have := increasing (show j+1 ≤ i by omega)
    omega

theorem misses_exact {j t : Nat} (hj : 1 ≤ j) (ht : 1 ≤ t) :
    ¬ cheap (scale j ^ (2^t)) := by
  rw [← powers]
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rw [Nat.add_succ]
  apply between (j := j+s)
  · rw [scale]
    have := grows (j+s)
    have h := Nat.mul_le_mul_right (scale (j+s)) (show 3 ≤ scale (j+s) by omega)
    omega
  · change scale (j+s+1) < 2*scale (j+s+1)
    have := grows (j+s+1)
    omega

theorem misses_interior {j t n : Nat} (lo : 2*scale j^(2^t) < n)
    (hi : n < scale j^(2^(t+1))) : ¬ cheap n := by
  rw [← powers] at lo
  rw [← powers, Nat.add_succ] at hi
  exact between lo (Nat.lt_of_lt_of_le hi (Nat.le_mul_of_pos_left _ (by decide)))

/-- Any fixed power greater than two eventually satisfies this condition.
    Exact powers of two in the exponent use the first branch. -/
def Bracketed (link : Nat → Nat) : Prop :=
  ∃ t J, 1 ≤ t ∧ ∀ j, J ≤ j → link (scale j) = scale j^(2^t) ∨
    (2*scale j^(2^t) < link (scale j) ∧ link (scale j) < scale j^(2^(t+1)))

theorem pointwise {link : Nat → Nat} (h : Bracketed link) :
    ∃ M, ∀ m, M ≤ m → cheap (link m) → ¬ difficult m := by
  obtain ⟨t,J,pos,shape⟩ := h
  refine ⟨scale J + 1, ?_⟩
  rintro _ big ok ⟨j,rfl⟩
  have later : J < j := by
    apply Nat.lt_of_not_ge
    intro early
    have := increasing early
    omega
  rcases shape j (by omega) with eq | ⟨lo,hi⟩
  · rw [eq] at ok
    exact misses_exact (by omega) pos ok
  · exact misses_interior lo hi ok

#print axioms grows
#print axioms increasing
#print axioms powers
#print axioms no_late_success
#print axioms bounded_hit
#print axioms hits_each_square
#print axioms between
#print axioms misses_exact
#print axioms misses_interior
#print axioms pointwise
end Intervals156.Lengths
