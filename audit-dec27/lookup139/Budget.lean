import Std
namespace Budget139

def complete (m : Nat) (buckets : List Nat) : Nat := (buckets.map (· / m)).sum

theorem leftovers {m : Nat} (pos : 0 < m) (buckets : List Nat) :
    buckets.sum ≤ m * complete m buckets + buckets.length * m := by
  induction buckets with
  | nil => simp [complete]
  | cons x xs ih =>
    have h := Nat.div_add_mod x m
    have small := Nat.mod_lt x pos
    simp only [complete,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.mul_add] at *
    omega

theorem pack {m P τ : Nat} (buckets : List Nat) (large : 8 ≤ m)
    (count : buckets.length * m * m = P)
    (enough : P ≤ 4 * buckets.sum) (target : 8 * (m * τ) = P) :
    τ ≤ complete m buckets := by
  have waste := Nat.mul_le_mul_left (buckets.length * m) large
  have space := leftovers (m := m) (by omega) buckets
  apply Nat.le_of_mul_le_mul_left _ (show 0 < m by omega)
  omega

-- Every legal width fills exactly the same number of bits per array.
theorem compare_pow (i j B : Nat) (fit : 3 * 2^i ≤ B) (full : B < 6 * 2^j) : i ≤ j := by
  apply Nat.le_of_not_lt
  intro h
  have ge := Nat.pow_le_pow_right (n := 2) (by decide) (show j+1 ≤ i by omega)
  rw [Nat.pow_succ] at ge
  omega

theorem common_payload (i j B : Nat)
    (fi : 3 * 2^i ≤ B) (gi : B < 6 * 2^i)
    (fj : 3 * 2^j ≤ B) (gj : B < 6 * 2^j) : 2^i = 2^j := by
  rw [Nat.le_antisymm (compare_pow i j B fi gj) (compare_pow j i B fj gi)]

theorem array_pow (s j : Nat) :
    2^s * 2^j * 2^(2^j) = 2^(s+j+2^j) := by rw [Nat.pow_add, Nat.pow_add]

theorem gate_budget {W v d P τ m : Nat} (h : W ≤ d*v) (target : 8 * (m*τ) = P) :
    d^2 * (P * W) ≤ 8 * (d^3 * (τ * v * m)) := by
  rw [← target]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h))
  rw [show d^3 = d^2 * d from Nat.pow_succ d 2]
  exact Nat.le_of_eq (by ac_rfl)

theorem slices {p r v d : Nat} (small : d ≤ v) (top : v ≤ r) (root : r*r ≤ p) :
    d*v ≤ p := Nat.le_trans (Nat.mul_le_mul (Nat.le_trans small top) top) root

theorem widths {j z k : Nat} (h : 1 ≤ j) (u : j ≤ k) :
    2 * 2^z ≤ 2^(z+j) ∧ 2^(z+j) ≤ 2^k * 2^z := by
  rw [Nat.pow_add, Nat.mul_comm (2^z)]
  exact ⟨Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (n := 2) (by decide) h),
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (n := 2) (by decide) u)⟩

#print axioms leftovers
#print axioms pack
#print axioms compare_pow
#print axioms common_payload
#print axioms array_pow
#print axioms gate_budget
#print axioms slices
#print axioms widths
end Budget139
