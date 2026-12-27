import Std

/- All integer bounds used in rounding a spread law. The free positions
   number d. A cylinder leaving l of them free has capacity r^l. -/
namespace Audit177

/-- Bound the contribution of one tier of cylinders leaving t+2 positions
    free. Each active cylinder consumes more than r^(t+1) incidences. -/
theorem tier {r d f h t : Nat} (rd : d ≤ r) (hr : 0 < r)
    (inc : r^(t+1) * h ≤ f * d^(t+2)) : r*h ≤ f*(d*d) := by
  have dtop : d^(t+2) ≤ d*d * r^t := by
    rw [Nat.add_comm t 2, Nat.pow_add, Nat.pow_two]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rd _)
  have h' := Nat.le_trans inc (Nat.mul_le_mul_left _ dtop)
  rw [Nat.pow_succ, Nat.mul_assoc, ← Nat.mul_assoc f, Nat.mul_comm _ (r^t)] at h'
  exact Nat.le_of_mul_le_mul_left h' (Nat.pow_pos hr)

theorem tiers {r d f : Nat} (rd : d ≤ r) (hr : 0 < r) (hs : List Nat)
    (inc : ∀ h ∈ hs, ∃ t : Nat, r^(t+1) * h ≤ f * d^(t+2)) :
    r * hs.sum ≤ hs.length * (f * (d*d)) := by
  induction hs with
  | nil => simp
  | cons h hs ih =>
    obtain ⟨t, bound⟩ := inc h (by simp)
    rw [List.sum_cons, Nat.mul_add, List.length_cons, Nat.succ_mul, Nat.add_comm _ (f*(d*d))]
    exact Nat.add_le_add (tier rd hr bound) (ih fun z hz => inc z (by simp [hz]))

/-- Besides the equation for the total, the short lines and all the
    remaining active cylinders together leave a nonzero direction. -/
theorem room {r d f lines : Nat} {hs : List Nat}
    (large : d*(d*d)*((d+1)*(d+2)) < r)
    (rd : d ≤ r) (many : d+2 ≤ f)
    (line : (d+1)*lines ≤ f*d)
    (length : hs.length ≤ d)
    (inc : ∀ h ∈ hs, ∃ t : Nat, r^(t+1) * h ≤ f * d^(t+2)) :
    1 + lines + hs.sum < f := by
  let Q := (d+1)*(d+2)
  have fp : 0 < f := by omega
  have rp : 0 < r := by omega
  have tail : hs.sum * Q < f := by
    have small := Nat.le_trans (tiers rd rp hs inc) (Nat.mul_le_mul_right _ length)
    rw [Nat.mul_left_comm d f] at small
    have h := Nat.mul_le_mul_right Q small
    rw [Nat.mul_assoc, Nat.mul_assoc f] at h
    have h' := Nat.lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_left large fp)
    rw [Nat.mul_comm f r] at h'
    exact Nat.lt_of_mul_lt_mul_left h'
  have h₁ : 1 * Q ≤ f * (d+1) := by
    rw [Nat.one_mul, Nat.mul_comm f]
    exact Nat.mul_le_mul_left _ many
  have h₂ : lines * Q ≤ f * d * (d+2) := by
    rw [Nat.mul_comm (d+1) lines] at line
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ line
  have hh := Nat.add_lt_add_of_le_of_lt (Nat.add_le_add h₁ h₂) tail
  have eq : f*(d+1) + f*d*(d+2) + f = f*Q := by
    unfold Q
    rw [Nat.mul_add (d+1) (d+1) 1, Nat.mul_one, Nat.mul_add f ((d+1)*(d+1)), Nat.mul_add f d 1]
    grind
  rw [eq, ← Nat.add_mul, ← Nat.add_mul] at hh
  exact Nat.lt_of_mul_lt_mul_right hh

/-- Once an integer capacity is released with j+1 floating entries,
    at least one slot must remain. All j+1 entries may round up. -/
theorem released {capacity fixed free final j : Nat}
    (slack : fixed < capacity) (left : free ≤ j + 1)
    (out : final ≤ fixed + free) : final ≤ capacity + j := by omega

/-- Bernoulli-type inequality used to absorb the integer rounding surplus. -/
theorem step (s j : Nat) : (s+1 + (j+1))*s ≤ (s+1+j)*(s+1) := by
  rw [← Nat.add_assoc, Nat.succ_mul, Nat.mul_succ]
  omega

theorem ratio (s j : Nat) : (s+1+j)*s^j ≤ (s+1)^(j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.pow_succ s, Nat.mul_comm (s^j), ← Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_right _ (step s j))
    rw [Nat.mul_comm (s+1+j), Nat.mul_assoc, Nat.pow_succ (s+1) (j+1), Nat.mul_comm _ (s+1)]
    exact Nat.mul_le_mul_left _ ih

/-- r = s+1, l=t+1, j pins. The cap is scaled by the final cardinality. -/
theorem cap (s j t count : Nat)
    (h : count ≤ (s+1)^(t+1) + j*(s+1)^t) :
    count * s^j ≤ (s+1)^(t+1+j) := by
  rw [Nat.pow_succ, Nat.mul_comm _ (s+1), ← Nat.add_mul] at h
  apply Nat.le_trans (Nat.mul_le_mul_right _ h)
  rw [Nat.mul_comm (s+1+j), Nat.mul_assoc, Nat.add_assoc t 1 j, Nat.pow_add (s+1) t, Nat.add_comm 1 j]
  exact Nat.mul_le_mul_left _ (ratio s j)

/-- The second moment comparison after multiplying through by 2q²s,
    with s=r-1 and q=2w. -/
theorem exponent_guard {s q : Nat} (big : 2*q ≤ s) :
    2*q*(s+1) ≤ (2*q+1)*s := by
  rw [Nat.mul_succ (2*q) s, Nat.succ_mul (2*q) s]
  omega

#print axioms tier
#print axioms tiers
#print axioms room
#print axioms released
#print axioms step
#print axioms ratio
#print axioms cap
#print axioms exponent_guard
end Audit177
