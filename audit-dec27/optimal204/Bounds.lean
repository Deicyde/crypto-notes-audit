import Std
namespace Opt204

theorem next (n : Nat) : ((n+1 : Nat) : Rat) = (n : Rat) + 1 := by
  rw [Rat.natCast_add]
  rfl

def survival (f : Nat → Rat) : Nat → Rat
  | 0 => 1
  | k+1 => survival f k * f k

theorem prod (f : Nat → Rat) (i : Nat) (h : ∀ j, j < i → 0 ≤ f j ∧ f j ≤ 1) :
    0 ≤ survival f i ∧ survival f i ≤ 1 := by
  induction i with
  | zero => simp [survival] <;> decide
  | succ i ih =>
    obtain ⟨l,r⟩ := ih (fun j hj => h j (by omega))
    obtain ⟨a,b⟩ := h i (by omega)
    rw [survival]
    exact ⟨Rat.mul_nonneg l a, Rat.le_trans (Rat.mul_le_mul_of_nonneg_left b l) (by rw [Rat.mul_one]; exact r)⟩

theorem decay {a : Rat} (l : 0 ≤ a) (r : a ≤ 1) (m n : Nat) (h : m ≤ n) : a^n ≤ a^m := by
  induction n with
  | zero => rw [show m = 0 by omega]; exact Rat.le_refl
  | succ n ih =>
    by_cases e : m = n+1
    · rw [e]; exact Rat.le_refl
    · have s := Rat.mul_le_mul_of_nonneg_left r (Rat.pow_nonneg (n:=n) l)
      rw [Rat.pow_succ]
      exact Rat.le_trans (by rwa [Rat.mul_one] at s) (ih (by omega))

theorem raise {a b : Rat} (l : 0 ≤ a) (r : a ≤ b) (n : Nat) : a^n ≤ b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Rat.pow_succ,Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih l)
      (Rat.mul_le_mul_of_nonneg_left r (Rat.pow_nonneg (Rat.le_trans l r)))

theorem bern {a : Rat} (l : 0 ≤ a) (r : a ≤ 1) (n : Nat) :
    1 - n*a ≤ (1-a)^n := by
  induction n with
  | zero => simp; grind
  | succ n ih =>
    have s := Rat.mul_le_mul_of_nonneg_right ih (show 0 ≤ 1-a by grind)
    have nn := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a:=n)) l) l
    rw [Rat.pow_succ,next]
    grind

theorem approx {a e : Rat} (l : 0 ≤ a) (r : a ≤ 1) (ne : 0 ≤ e) (f : Nat → Rat) (h : Nat)
    (unit : ∀ i, i < h → 0 ≤ f i ∧ f i ≤ 1) (low : ∀ i, i < h → a-e ≤ f i) :
    a^h - h*e ≤ survival f h := by
  induction h with
  | zero => simp [survival]; grind
  | succ h ih =>
    have init : ∀ i, i < h → 0 ≤ f i ∧ f i ≤ 1 := fun i hi => unit i (by omega)
    obtain ⟨p,q⟩ := prod f h init
    have u := Rat.mul_le_mul_of_nonneg_left (low h (by omega)) p
    have v := Rat.mul_le_mul_of_nonneg_right q ne
    have w := Rat.mul_le_mul_of_nonneg_right (ih init (fun i hi => low i (by omega))) l
    have z := Rat.mul_le_mul_of_nonneg_left r (Rat.mul_nonneg (Rat.natCast_nonneg (a:=h)) ne)
    rw [survival,Rat.pow_succ,next]
    grind

theorem miss {a : Rat} (l : 0 ≤ a) (f : Nat → Rat) (h : Nat)
    (unit : ∀ i, i < h → 0 ≤ f i ∧ f i ≤ 1) (high : ∀ i, i < h → f i ≤ a) :
    survival f h ≤ a^h := by
  induction h with
  | zero => simp [survival] <;> decide
  | succ h ih =>
    have init : ∀ i, i < h → 0 ≤ f i ∧ f i ≤ 1 := fun i hi => unit i (by omega)
    have p := (prod f h init).1
    have s := Rat.mul_le_mul_of_nonneg_left (high h (by omega)) p
    have t := Rat.mul_le_mul_of_nonneg_right (ih init (fun i hi => high i (by omega))) l
    rw [survival,Rat.pow_succ]
    exact Rat.le_trans s t

#print axioms next
#print axioms prod
#print axioms decay
#print axioms raise
#print axioms bern
#print axioms approx
#print axioms miss
end Opt204
