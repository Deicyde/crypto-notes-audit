import Std

/-! The exact cutoff for the literal mixed-radix length bound in note 158. -/
namespace Descriptions

def budget (m : Nat) : Nat := 2^m / m
def base (m s : Nat) : Nat := m+s+2
def count (m s : Nat) : Nat := (m+s+2)^(s+1) * 20^(4*s+1)
def leading (m s : Nat) : Nat := (m+s+2)^s * 20^(4*s+1)

theorem radix (m s : Nat) :
    leading m s = 20 * (160000 * base m s)^s ∧ count m s = 20 * base m s * (160000 * base m s)^s := by
  unfold leading base count
  rw [Nat.pow_succ 20, Nat.pow_mul, show (20:Nat)^4 = 160000 by decide, Nat.mul_pow,
    Nat.pow_succ (m+s+2)]
  constructor <;> ac_rfl

theorem bernoulli {b d a : Nat} (inc : b+d ≤ a) (t : Nat) :
    (b+t*d)*b^t ≤ b*a^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have step : (b+(t+1)*d)*b ≤ (b+t*d)*a := by
      apply Nat.le_trans _ (Nat.mul_le_mul_left (b+t*d) inc)
      simp only [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm, Nat.mul_comm]
      omega
    calc
      _ = (b+(t+1)*d)*b*b^t := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ (b+t*d)*a*b^t := Nat.mul_le_mul_right _ step
      _ = (b+t*d)*b^t*a := by ac_rfl
      _ ≤ b*a^t*a := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [Nat.pow_succ a, Nat.mul_assoc]

theorem amplify {b d a t u s : Nat} (pos : 0 < b) (inc : b+d ≤ a) (double : b ≤ t*d)
    (room : t*u ≤ s) : 2^u*b^s ≤ a^s := by
  have one : 2*b^t ≤ a^t := by
    apply Nat.le_of_mul_le_mul_left _ pos
    calc
      _ = (b+b)*b^t := by rw [← Nat.two_mul]; ac_rfl
      _ ≤ (b+t*d)*b^t := Nat.mul_le_mul_right _ (Nat.add_le_add_left double b)
      _ ≤ b*a^t := bernoulli inc t
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le room
  rw [hr, Nat.pow_add b, Nat.pow_add a, Nat.pow_mul, Nat.pow_mul, ← Nat.mul_assoc, ← Nat.mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left one u) (Nat.pow_le_pow_left (by omega) r)

theorem grows (m : Nat) (large : 16 ≤ m) : 2*m*(m+2)*m ≤ 2^m := by
  induction large with
  | refl => decide
  | @step m hm ih =>
    rw [Nat.pow_succ]
    have pos : 0 < m := Nat.lt_of_lt_of_le (by decide : 0 < 16) hm
    have p := Nat.mul_le_mul_left (m*m) hm
    have q := Nat.mul_le_mul_left m hm
    simp only [Nat.succ_eq_add_one, Nat.two_mul, Nat.mul_two, Nat.add_mul, Nat.mul_add, Nat.mul_one] at ih ⊢
    omega

theorem size {m s : Nat} (large : 16 ≤ m) (h : s = budget m) :
    2*m*(m+2) ≤ s ∧ m*s ≤ 2^m ∧ 2^m < m*(s+1) := by
  subst s
  exact ⟨(Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr (grows m large), Nat.mul_div_le _ _,
    by rw [Nat.mul_comm]; exact (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mp (Nat.lt_succ_self _)⟩

theorem overflow {m s : Nat} (large : 16 ≤ m) (small : m ≤ 160000) (h : s = budget m) :
    2^(2^m-1) < leading m s := by
  obtain ⟨many, _, rem⟩ := size large h
  let t := s/m
  have ms : m*(t+1) > s := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mp (Nat.lt_succ_self _)
  have mt : m ≤ t := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr (by
    have l := Nat.mul_le_mul_left m (show m ≤ m+2 by omega)
    rw [Nat.mul_assoc] at many
    omega)
  have factor : s+1 ≤ t*(m+1) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm t]
    rw [Nat.mul_add, Nat.mul_one] at ms
    omega
  have inc : 2^m + m*(m+1) ≤ 160000 * base m s := by
    apply Nat.le_trans _ (Nat.mul_le_mul_right (base m s) small)
    simp only [base, Nat.mul_add, Nat.mul_one, Nat.mul_two] at rem ⊢
    omega
  have d : 2^m ≤ t*(m*(m+1)) := by
    rw [Nat.mul_left_comm]
    exact Nat.le_trans (Nat.le_of_lt rem) (Nat.mul_le_mul_left m factor)
  have amp := amplify (Nat.two_pow_pos m) inc d (Nat.div_mul_le_self s m)
  rw [(radix m s).1]
  have exp : 2^m-1 < m + m*s := by rw [Nat.mul_add, Nat.mul_one] at rem; omega
  calc
    _ < 2^(m+m*s) := Nat.pow_lt_pow_right (by decide) exp
    _ = 2^m*(2^m)^s := by rw [Nat.pow_add, Nat.pow_mul]
    _ ≤ _ := Nat.le_trans amp (Nat.le_mul_of_pos_left _ (by decide))

theorem fits {m s : Nat} (large : 160001 ≤ m) (h : s = budget m) :
    count m s ≤ 2^(2^m-1) := by
  obtain ⟨many, bound, rem⟩ := size (by omega) h
  have save : 2 * (160000 * base m s) + (s+1) ≤ 2 * 2^m := by
    have factor := Nat.mul_le_mul_right s (show 160001 ≤ m by omega)
    have spare := Nat.mul_le_mul_right (m+2) (show 2*160001 ≤ 2*m by omega)
    rw [Nat.add_mul 160000 1 s, Nat.one_mul] at factor
    rw [Nat.mul_assoc 2 160001, Nat.add_mul 160000 1 (m+2), Nat.one_mul] at spare
    rw [show base m s = s+(m+2) by unfold base; omega, Nat.mul_add 160000]
    omega
  let d := 2^m - 160000 * base m s
  have inc : 160000 * base m s + d ≤ 2^m := by unfold d; omega
  have big : s+1 ≤ 2*d := by unfold d; omega
  have dbl : 160000 * base m s ≤ (2*m)*d := by
    rw [Nat.mul_comm 2, Nat.mul_assoc]
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) inc) (Nat.le_trans (Nat.le_of_lt rem) (Nat.mul_le_mul_left m big))
  have amp := amplify (by unfold base; omega : 0 < 160000 * base m s) inc dbl
    (Nat.le_trans (Nat.mul_le_mul_left (2*m) (show m+1 ≤ m+2 by omega)) many)
  have cheap : 20 * base m s ≤ 2^m := by omega
  rw [(radix m s).2]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ _), ← Nat.pow_succ, show Nat.succ (2^m-1) = 2^m by have := Nat.two_pow_pos m; omega]
  calc
    _ ≤ 2^(m+1) * (160000 * base m s)^s :=
      Nat.mul_le_mul_right _ (by rw [Nat.pow_succ, Nat.mul_comm 2]; exact Nat.mul_le_mul_right _ cheap)
    _ ≤ (2^m)^s := amp
    _ ≤ _ := by rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide) bound

theorem small_overflow (m : Nat) (small : m < 16) :
    2^(2^m-1) < leading m (budget m) := by
  have test : ∀ i : Fin 16, 2^i.val ≤ 4*(4*budget i.val+1) := by decide
  have e := test ⟨m,small⟩
  change 2^m ≤ 4*(4*budget m+1) at e
  have pos : 0 < (m+budget m+2)^(budget m) := Nat.pow_pos (by omega)
  calc
    _ < 2^(4*(4*budget m+1)) := Nat.pow_lt_pow_right (by decide) (by have := Nat.two_pow_pos m; omega)
    _ = (2^4)^(4*budget m+1) := Nat.pow_mul _ _ _
    _ ≤ 20^(4*budget m+1) := Nat.pow_le_pow_left (by decide) _
    _ ≤ _ := Nat.le_mul_of_pos_left _ pos

theorem leading_overflow {m : Nat} (small : m ≤ 160000) :
    2^(2^m-1) < leading m (budget m) := by
  by_cases large : 16 ≤ m
  · exact overflow large small rfl
  · exact small_overflow m (by omega)

/-- Whatever the opcodes, a nonzero last address digit cannot fit. -/
theorem nonzero_digit {m D : Nat} (small : m ≤ 160000)
    (used : 0 < D / 20^(4*budget m+1) / base m (budget m)^(budget m) % base m (budget m)) :
    2^(2^m-1) < D := by
  have val := Nat.lt_of_lt_of_le used (Nat.mod_le _ _)
  have pos : 0 < base m (budget m)^(budget m) := Nat.pow_pos (by unfold base; omega)
  have room := (Nat.le_div_iff_mul_le pos).mp
    (show 1 ≤ D / 20^(4*budget m+1) / base m (budget m)^(budget m) from val)
  rw [Nat.one_mul] at room
  exact Nat.lt_of_lt_of_le (leading_overflow small)
    ((Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 20))).mp room)

theorem exact_cutoff (m : Nat) :
    count m (budget m) ≤ 2^(2^m-1) ↔ 160001 ≤ m := by
  refine ⟨fun h => ?_, fun hm => fits hm rfl⟩
  apply Nat.le_of_not_gt
  intro bad
  have low := leading_overflow (m := m) (by omega)
  have mono : leading m (budget m) ≤ count m (budget m) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  exact Nat.not_le_of_lt low (Nat.le_trans mono h)

/-- The entire opcode field alone fits well before the address field does. -/
theorem opcodes_fit {m : Nat} (large : 21 ≤ m) :
    20^(4*budget m+1) ≤ 2^(2^m-1) := by
  obtain ⟨many, bound, _⟩ := size (m := m) (by omega) rfl
  have a := Nat.mul_le_mul_right (budget m) large
  have b := Nat.mul_le_mul_right (m+2) (show 42 ≤ 2*m by omega)
  calc
    _ ≤ (2^5)^(4*budget m+1) := Nat.pow_le_pow_left (by decide) _
    _ = 2^(5*(4*budget m+1)) := (Nat.pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

#print axioms opcodes_fit
#print axioms radix
#print axioms bernoulli
#print axioms amplify
#print axioms grows
#print axioms size
#print axioms overflow
#print axioms fits
#print axioms small_overflow
#print axioms leading_overflow
#print axioms nonzero_digit
#print axioms exact_cutoff
end Descriptions
