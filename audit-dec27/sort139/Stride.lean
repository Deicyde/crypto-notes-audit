import Std

namespace SortingAudit

def stride (d l : Nat) : Nat :=
  2 ^ (d * (l / (d * d)) + l % (d * d) / d) * 3 ^ (l % (d * d) % d)

theorem stride_eq (d l : Nat) :
    stride d l = 2 ^ (l / d) * 3 ^ (l % d) := by
  unfold stride
  rw [Nat.mod_mul_right_div_self, Nat.mod_mul_left_mod,
      ← Nat.div_div_eq_div_mul, Nat.div_add_mod]

theorem pow3_odd (a : Nat) : 3 ^ a % 2 = 1 := by
  induction a with
  | zero => decide
  | succ a ih => rw [Nat.pow_succ]; omega

theorem factor_eq (s t a b : Nat) (h : 2^s * 3^a = 2^t * 3^b) :
    s = t ∧ a = b := by
  induction s generalizing t with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul] at h
    cases t with
    | zero =>
      rw [Nat.pow_zero, Nat.one_mul] at h
      rcases Nat.lt_trichotomy a b with p | p | p
      · have := Nat.pow_lt_pow_right (a:=3) (by decide) p
        omega
      · exact ⟨rfl,p⟩
      · have := Nat.pow_lt_pow_right (a:=3) (by decide) p
        omega
    | succ t =>
      rw [Nat.pow_succ, Nat.mul_right_comm] at h
      have := pow3_odd a
      omega
  | succ s ih =>
    cases t with
    | zero =>
      rw [Nat.pow_zero, Nat.one_mul, Nat.pow_succ, Nat.mul_right_comm] at h
      have := pow3_odd b
      omega
    | succ t =>
      rw [Nat.pow_succ, Nat.pow_succ 2 t, Nat.mul_right_comm, Nat.mul_right_comm (2^t)] at h
      obtain ⟨x,y⟩ := ih t (by omega)
      exact ⟨congrArg Nat.succ x, y⟩

def Selected (c a : Nat) : Prop := 2^a ≤ c % (2 ^ (a+1))

theorem mod_mono (c a b : Nat) (h : a ≤ b) : c % 2^a ≤ c % 2^b := by
  calc
    _ = c % 2^b % 2^a := (Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h)).symm
    _ ≤ _ := Nat.mod_le _ _

theorem selected_lt (c a b : Nat) (ha : Selected c a) (h : a < b) :
    c % 2^a < c % 2^b :=
  Nat.lt_of_lt_of_le (Nat.mod_lt c (Nat.two_pow_pos a)) (Nat.le_trans ha (mod_mono c (a+1) b h))

def twos (c a b : Nat) := b + c % 2^b / 2^a

theorem twos_lt (c a b e : Nat) (h : b < e) : twos c a b < twos c a e := by
  have := Nat.div_le_div_right (c:=2^a) (mod_mono c b e (Nat.le_of_lt h))
  unfold twos
  omega

def offset (c a b : Nat) := 2^b * stride (2^a) (c % 2^b)

theorem offset_eq (c a b : Nat) (hab : a ≤ b) :
    offset c a b = 2^(twos c a b) * 3^(c % 2^a) := by
  unfold offset twos
  rw [stride_eq, Nat.mod_mod_of_dvd c (Nat.pow_dvd_pow 2 hab),
      ← Nat.mul_assoc, ← Nat.pow_add]

theorem offset_injective (c a b d e : Nat)
    (ha : Selected c a) (hd : Selected c d) (hab : a ≤ b) (hde : d ≤ e)
    (h : offset c a b = offset c d e) : a = d ∧ b = e := by
  rw [offset_eq c a b hab, offset_eq c d e hde] at h
  obtain ⟨u,v⟩ := factor_eq _ _ _ _ h
  have ad : a = d := by
    rcases Nat.lt_trichotomy a d with lt | eq | gt
    · have := selected_lt c a d ha lt
      omega
    · exact eq
    · have := selected_lt c d a hd gt
      omega
  subst d
  rcases Nat.lt_trichotomy b e with lt | eq | gt
  · have := twos_lt c a b e lt
    omega
  · exact ⟨rfl,eq⟩
  · have := twos_lt c a e b gt
    omega

end SortingAudit

#print axioms SortingAudit.stride_eq
#print axioms SortingAudit.pow3_odd
#print axioms SortingAudit.factor_eq
#print axioms SortingAudit.mod_mono
#print axioms SortingAudit.selected_lt
#print axioms SortingAudit.twos_lt
#print axioms SortingAudit.offset_eq
#print axioms SortingAudit.offset_injective
