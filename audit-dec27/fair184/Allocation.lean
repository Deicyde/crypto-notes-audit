import Std

/-!
Note 184. Work in units of X outcomes, where X is the number of
addresses. There are h equally likely component lists. One list
always accepts and consists of one diagonal row at each address.
A component of size b*X has b rows per address in every slot.
-/
namespace Fair184

def copies (a h b : Nat) := a / h / b + 1
def units (a h b : Nat) := copies a h b * b

theorem round {a h b : Nat} (hh : 0 < h) (hb : 0 < b) :
    a < h * units a h b ∧ units a h b ≤ a / h + b := by
  have hi := Nat.div_add_mod (a / h) b
  have low := Nat.mod_lt (a / h) hb
  have step : a / h < units a h b := by
    unfold units copies
    rw [Nat.succ_mul, Nat.mul_comm (a/h/b) b]
    omega
  have rem := Nat.mod_lt a hh
  have eq := Nat.div_add_mod a h
  have gain := Nat.mul_le_mul_left h step
  rw [Nat.mul_succ] at gain
  constructor
  · omega
  · unfold units copies
    rw [Nat.succ_mul, Nat.mul_comm (a/h/b) b]
    omega

theorem total {a h B : Nat} (hh : 0 < h) (bs : List Nat)
    (sizes : ∀ b ∈ bs, 0 < b ∧ b ≤ B) :
    (bs.map (units a h)).sum ≤ bs.length * (a / h + B) := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨pos,small⟩ := sizes b (by simp)
    have next := ih fun x hx => sizes x (by simp [hx])
    have le := (round (a := a) hh pos).2
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-- Enough space for all rounded components and a positive number of
whole copies of the always-accepting list. -/
theorem budget {a h B : Nat} (hh : 0 < h) (_hb : 0 < B)
    (big : h * (h * B) ≤ a) (bs : List Nat) (count : bs.length + 1 = h)
    (sizes : ∀ b ∈ bs, 0 < b ∧ b ≤ B) :
    (bs.map (units a h)).sum + B ≤ a := by
  have bound := total (a := a) hh bs sizes
  have room : h * B ≤ a / h := (Nat.le_div_iff_mul_le hh).mpr (by rw [Nat.mul_comm]; exact big)
  have avail : h * (a / h) ≤ a := Nat.mul_div_le a h
  rw [← count, Nat.succ_mul] at room avail
  rw [Nat.mul_add, ← count] at bound
  rw [← count]
  omega

/-- The allocation gives every slot exactly a outcomes per address. -/
theorem uniform_count {a h B : Nat} (hh : 0 < h) (hb : 0 < B)
    (big : h * (h * B) ≤ a) (bs : List Nat) (count : bs.length + 1 = h)
    (sizes : ∀ b ∈ bs, 0 < b ∧ b ≤ B) :
    ∃ filler > 0, (bs.map (units a h)).sum + filler = a := by
  have cap := budget hh hb big bs count sizes
  exact ⟨a - (bs.map (units a h)).sum, by omega, by omega⟩

/-- For a component with r rejecting rows, compare r*copies/(a*X)
to r/(h*b*X) by cross multiplication and cancel X. -/
theorem improves {a h b r : Nat} (hh : 0 < h) (hb : 0 < b) (hr : 0 < r) :
    r*a < (r*copies a h b)*(h*b) := by
  have more := Nat.mul_lt_mul_of_pos_left (round (a := a) hh hb).1 hr
  unfold units at more
  rw [Nat.mul_left_comm h (copies a h b) b] at more
  simpa only [Nat.mul_assoc] using more

/-- The displayed mixture samples all eight component lists. If
each contains at least X entries and the largest has B*X entries,
the original coin budget is already large enough. -/
theorem existing_budget {x q a B : Nat} (two : 2 ≤ x) (field : q ≤ x)
    (room : 8 * x^7 * B ≤ a) : (8*(q-1)) * (8*(q-1) * B) ≤ a := by
  have f : 8 ≤ x^5 := Nat.le_trans (by decide : 8 ≤ 2^5) (Nat.pow_le_pow_left two _)
  have small := Nat.mul_le_mul_right (x^2) f
  have scale : 8*x^2 ≤ x^7 := by
    rw [show 7 = 5+2 by decide,Nat.pow_add]
    exact small
  have mono := Nat.mul_le_mul_left 8 (Nat.le_trans (Nat.sub_le q 1) field)
  have sq := Nat.mul_le_mul mono mono
  rw [← Nat.mul_assoc]
  refine Nat.le_trans (Nat.mul_le_mul_right B ?_) room
  refine Nat.le_trans sq ?_
  rw [Nat.mul_mul_mul_comm, ← Nat.pow_two x, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ scale

#print axioms existing_budget
#print axioms round
#print axioms total
#print axioms budget
#print axioms uniform_count
#print axioms improves
end Fair184
