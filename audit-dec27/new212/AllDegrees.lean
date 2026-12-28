import Std

/- Integer accounting for a fixed degree list. H e is an unnormalized
   dimension, K e the proposed lower bound per copy. -/
namespace Audit212

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => total f k + f k

def excess (b : Nat) (H K : Nat → Nat) (e : Nat) : Nat :=
  H e - b * K e

theorem after_cutoff {H K : Nat → Nat} {L b : Nat} (pos : 0 < b)
    (lower : ∀ e, b * K e ≤ H e)
    (generated : ∀ e, H e = 0 → H (e+1) = 0) (zero : H L = 0) :
    ∀ e, L ≤ e → H e = 0 ∧ K e = 0 := by
  intro e le
  have hz : H e = 0 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
    induction k with
    | zero => exact zero
    | succ k ih => exact generated _ (ih (by omega))
  have small := Nat.le_trans (Nat.le_mul_of_pos_left (K e) pos) (lower e)
  exact ⟨hz, by omega⟩

theorem scaled_sum (f : Nat → Nat) {s b L : Nat}
    (bound : ∀ e, e < L → s * f e ≤ b) :
    s * total f L ≤ L * b := by
  induction L with
  | zero => simp [total]
  | succ k ih =>
    rw [total, Nat.mul_add, Nat.succ_mul]
    exact Nat.add_le_add (ih fun e h => bound e (by omega)) (bound k (by omega))

theorem close_block {H K : Nat → Nat} {L b q : Nat} (pos : 0 < L)
    (close : ∀ e, e < L → 2*q*L * excess b H K e ≤ b) :
    2*q * total (excess b H K) L ≤ b := by
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [← Nat.mul_assoc, Nat.mul_comm L (2*q)]
  exact scaled_sum _ close

theorem pad_entry {h g k b : Nat} (low : b*k ≤ h) (small : k ≤ g) (a t : Nat) :
    a*h + t*g - (a*b+t)*k = a*(h - b*k) + t*(g - k) := by
  have x := Nat.mul_le_mul_left a low
  have y := Nat.mul_le_mul_left t small
  rw [Nat.add_mul, Nat.mul_assoc a b k, Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
  omega

theorem pad_total {H G K : Nat → Nat} {b : Nat} (low : ∀ e, b*K e ≤ H e)
    (small : ∀ e, K e ≤ G e) (a t L : Nat) :
    total (excess (a*b+t) (fun e => a*H e + t*G e) K) L =
    a * total (excess b H K) L + t * total (excess 1 G K) L := by
  induction L with
  | zero => simp [total]
  | succ k ih =>
    simp only [total, ih, Nat.mul_add]
    have at_k := pad_entry (low k) (small k) a t
    simp only [excess, Nat.one_mul] at *
    omega

/-- A block of rank b with twice the requested accuracy and a bounded
    scalar filler produce the requested error at every large rank r. -/
theorem any_large_rank {b B E C G q r : Nat} (pos : 0 < b) (size : b ≤ B)
    (close : 2*q * E ≤ b) (cost : G ≤ C) (large : 2*q * (B*C) < r) :
    ∃ a t : Nat, t < b ∧ a*b+t = r ∧ q * (a*E+t*G) < r := by
  let a := r / b
  let t := r % b
  have rem : t < b := Nat.mod_lt _ pos
  have eq : a*b+t = r := by rw [Nat.mul_comm]; exact Nat.div_add_mod r b
  refine ⟨a,t,rem,eq,?_⟩
  have first : 2*q * (a*E) ≤ r := by
    rw [← Nat.mul_assoc, Nat.mul_comm (2*q) a, Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left a close) (by omega)
  have last : 2*q * (t*G) < r :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt rem) size) cost)) large
  have both : 2*q * (a*E+t*G) < r+r := by
    rw [Nat.mul_add]
    omega
  rw [Nat.mul_assoc] at both
  omega

#print axioms after_cutoff
#print axioms scaled_sum
#print axioms close_block
#print axioms pad_entry
#print axioms pad_total
#print axioms any_large_rank
end Audit212
