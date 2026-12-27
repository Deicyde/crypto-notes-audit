import Std

/- A finite Boolean version of the cubic in note 150, Definition 6.1.
   In each array the first index is the block. Out-of-range entries are ignored. -/
namespace Audit150

def total (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => total f n ^^ f n

theorem total_congr {f g : Nat → Bool} (n : Nat) (agree : ∀ i, i < n → f i = g i) :
    total f n = total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, total, ih (fun i h => agree i (by omega)), agree n (by omega)]

theorem total_zero {f : Nat → Bool} (n : Nat) (off : ∀ i, i < n → f i = false) :
    total f n = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, ih (fun i h => off i (by omega)), off n (by omega)]
    rfl

theorem total_clip {f g : Nat → Bool} {n m : Nat} (le : n ≤ m)
    (agree : ∀ i, i < m → f i = if i < n then g i else false) :
    total f m = total g n := by
  induction m with
  | zero =>
    have : n = 0 := by omega
    subst n
    rfl
  | succ m ih =>
    by_cases eq : n = m + 1
    · subst n
      exact total_congr _ fun i hi => (agree i hi).trans (ite_eq_left hi)
    · rw [total, agree m (by omega), ite_eq_right (by omega), Bool.xor_false]
      exact ih (by omega) (fun i hi => agree i (by omega))

structure Shape where
  blocks : Nat
  span : Nat
  len : Nat → Nat → Nat

abbrev Bits := Nat → Nat → Nat → Bool

def parity (s : Shape) (x : Bits) (b i : Nat) := total (x b i) (s.len b i)

def term (s : Shape) (a x : Bits) (b i j : Nat) :=
  if i < j ∧ 0 < s.len b i ∧ 0 < s.len b j then
    a b i j && parity s x b i && parity s x b j
  else false

def cubic (s : Shape) (a x : Bits) :=
  total (fun b => total (fun i => total (term s a x b i) s.span) s.span) s.blocks

def pinData (t : Shape) (x : Bits) : Bits := fun b i k =>
  if b < t.blocks ∧ i < t.span ∧ k < t.len b i then x b i k else false

def pinCoeff (t : Shape) (a : Bits) : Bits := fun b i j =>
  if b < t.blocks ∧ i < t.span ∧ j < t.span ∧ i < j ∧ 0 < t.len b i ∧ 0 < t.len b j
  then a b i j else false

structure Fits (s t : Shape) : Prop where
  blocks : t.blocks ≤ s.blocks
  span : t.span ≤ s.span
  len : ∀ b i, b < t.blocks → i < t.span → t.len b i ≤ s.len b i

variable {s t : Shape}

theorem pinned_parity (fit : Fits s t) (x : Bits) {b i : Nat} (hb : b < t.blocks) (hi : i < t.span) :
    parity s (pinData t x) b i = parity t x b i := by
  apply total_clip (fit.len b i hb hi)
  intro k _
  simp [pinData, hb, hi]

theorem pinned_term (fit : Fits s t) (a x : Bits) {b i j : Nat}
    (hb : b < t.blocks) (hi : i < t.span) (hj : j < t.span) :
    term s (pinCoeff t a) (pinData t x) b i j = term t a x b i j := by
  by_cases h : i < j ∧ 0 < t.len b i ∧ 0 < t.len b j
  · have hs : i < j ∧ 0 < s.len b i ∧ 0 < s.len b j :=
      ⟨h.1, Nat.lt_of_lt_of_le h.2.1 (fit.len b i hb hi),
        Nat.lt_of_lt_of_le h.2.2 (fit.len b j hb hj)⟩
    rw [term, term, ite_eq_left hs, ite_eq_left h, pinned_parity fit x hb hi, pinned_parity fit x hb hj]
    rw [pinCoeff, ite_eq_left ⟨hb, hi, hj, h⟩]
  · have zero : pinCoeff t a b i j = false :=
      ite_eq_right (fun hh => h hh.2.2.2)
    simp [term, zero, h]

theorem pinned_off (s t : Shape) (a x : Bits) (b i j : Nat)
    (outside : ¬(b < t.blocks ∧ i < t.span ∧ j < t.span)) :
    term s (pinCoeff t a) (pinData t x) b i j = false := by
  have zero : pinCoeff t a b i j = false :=
    ite_eq_right (fun hh => outside ⟨hh.1, hh.2.1, hh.2.2.1⟩)
  simp [term, zero]

theorem restriction (fit : Fits s t) (a x : Bits) :
    cubic s (pinCoeff t a) (pinData t x) = cubic t a x := by
  apply total_clip fit.blocks
  intro b _
  split
  next hb =>
    apply total_clip fit.span
    intro i _
    split
    next hi =>
      apply total_clip fit.span
      intro j _
      split
      next hj => exact pinned_term fit a x hb hi hj
      next hj => exact pinned_off s t a x b i j (by omega)
    next hi => exact total_zero _ (fun j _ => pinned_off s t a x b i j (by omega))
  next hb =>
    exact total_zero _ fun i _ => total_zero _ fun j _ => pinned_off s t a x b i j (by omega)

#print axioms total_congr
#print axioms total_zero
#print axioms total_clip
#print axioms pinned_parity
#print axioms pinned_term
#print axioms pinned_off
#print axioms restriction

end Audit150

namespace Audit150

/-- Translate the two inequalities in DepthThree.group to a half-open interval. -/
theorem group_interval (m r i v : Nat) (hr : 0 < r) :
    (i*m < (v+1)*r ∧ (v+1)*r ≤ (i+1)*m) ↔
    (i*m/r ≤ v ∧ v < (i+1)*m/r) := by
  rw [← Nat.div_lt_iff_lt_mul hr, ← Nat.le_div_iff_mul_le hr]
  omega

def lengthAt (m r i : Nat) := (i+1)*m/r - i*m/r

theorem lengthAt_bounds (m r i : Nat) (hr : 0 < r) :
    m/r ≤ lengthAt m r i ∧ lengthAt m r i ≤ m/r + 1 := by
  have low : i*m/r + m/r ≤ (i+1)*m/r := by
    rw [Nat.le_div_iff_mul_le hr, Nat.add_mul, Nat.succ_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
  have high : (i+1)*m/r < (i*m/r + 1) + (m/r + 1) := by
    rw [Nat.div_lt_iff_lt_mul hr, Nat.add_mul (i*m/r + 1), Nat.succ_mul i]
    exact Nat.add_lt_add ((Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self _))
      ((Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self _))
  have finish (a b c : Nat) (lo : a + c ≤ b) (hi : b < (a + 1) + (c + 1)) :
      c ≤ b - a ∧ b - a ≤ c + 1 := by omega
  exact finish _ _ _ low high

/-- B is the number of blocks, with a possibly incomplete last block. -/
def regular (m r h B : Nat) : Shape :=
  ⟨B, h, fun b i => if b*h + i < r then lengthAt m r (b*h+i) else 0⟩

theorem regular_fit {ms rs hs Bs mt rt ht Bt : Nat}
    (hrs : 0 < rs) (hrt : 0 < rt) (hb : Bt ≤ Bs) (hh : ht ≤ hs)
    (full : Bt*hs ≤ rs) (wide : mt/rt + 1 ≤ ms/rs) :
    Fits (regular ms rs hs Bs) (regular mt rt ht Bt) := by
  refine ⟨hb, hh, ?_⟩
  intro b i bl il
  change b < Bt at bl
  change i < ht at il
  have room : b*hs + i < rs := by
    have h := Nat.le_trans (Nat.mul_le_mul_right hs (show b+1 ≤ Bt from bl)) full
    rw [Nat.succ_mul] at h
    omega
  change (if b*ht+i < rt then lengthAt mt rt (b*ht+i) else 0) ≤
    (if b*hs+i < rs then lengthAt ms rs (b*hs+i) else 0)
  rw [ite_eq_left room]
  split
  · exact Nat.le_trans (lengthAt_bounds _ _ _ hrt).2
      (Nat.le_trans wide (lengthAt_bounds _ _ _ hrs).1)
  · exact Nat.zero_le _

theorem regular_restriction {ms rs hs Bs mt rt ht Bt : Nat}
    (hrs : 0 < rs) (hrt : 0 < rt) (hb : Bt ≤ Bs) (hh : ht ≤ hs)
    (full : Bt*hs ≤ rs) (wide : mt/rt + 1 ≤ ms/rs) (a x : Bits) :
    cubic (regular ms rs hs Bs) (pinCoeff (regular mt rt ht Bt) a)
      (pinData (regular mt rt ht Bt) x) = cubic (regular mt rt ht Bt) a x :=
  restriction (regular_fit hrs hrt hb hh full wide) a x

#print axioms group_interval
#print axioms lengthAt_bounds
#print axioms regular_fit
#print axioms regular_restriction

end Audit150
