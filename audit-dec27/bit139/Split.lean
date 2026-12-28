import Shear

namespace Bit139
variable {A : Type}

theorem perm_total {xs ys : List A} (h : xs.Perm ys) (f : A → Int) :
    total xs f = total ys f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [total,List.map_cons,List.sum_cons] at *; omega
  | swap => simp only [total,List.map_cons,List.sum_cons]; omega
  | trans _ _ h k => exact h.trans k

theorem right_mul (xs : List A) (r : Int) (f : A → Int) :
    total xs (fun i => f i * r) = total xs f * r := by
  rw [Int.mul_comm _ r, ← left_mul]
  exact congrArg (total xs) (funext fun _ => Int.mul_comm _ _)

def coefficient (xs : List A) (f char : A → Int) : Int :=
  total xs (fun x => f x * char x)

def splitSum (xs : List A) (op : A → A → A) (f : A → Int) (x : A) : Int :=
  total xs (fun y => f y * f (op y x))

/-- Unnormalized Fourier transform of the independent XOR split. -/
theorem split_coefficient (xs : List A) (op : A → A → A) (f char : A → Int)
    (perm : ∀ y, (xs.map (op y)).Perm xs)
    (law : ∀ y x, char x = char y * char (op y x)) :
    coefficient xs (splitSum xs op f) char = coefficient xs f char * coefficient xs f char := by
  have row (y : A) :
      total xs (fun x => f y * f (op y x) * char x) = f y * char y * coefficient xs f char := by
    have h := perm_total (perm y) (fun x => f x * char x)
    simp only [total,List.map_map,Function.comp_def] at h
    unfold coefficient
    rw [← show total xs (fun x => f (op y x) * char (op y x)) =
      total xs (fun x => f x * char x) from h, ← left_mul]
    apply congrArg (total xs)
    funext x
    conv => lhs; rw [law y x]
    ac_rfl
  unfold coefficient splitSum
  simp only [← right_mul]
  rw [interchange xs xs]
  simp only [coefficient] at row
  simp only [row, right_mul]

/-- Fourth moment of the nonconstant coefficients, with an arbitrary common scale. -/
theorem fourth (xs : List A) (f : A → Int) (cap : Int)
    (bound : ∀ x, f x * f x ≤ cap) :
    total xs (fun x => (f x*f x)*(f x*f x)) ≤ cap * total xs (fun x => f x*f x) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total,List.map_cons,List.sum_cons,Int.mul_add] at *
    exact Int.add_le_add (Int.mul_le_mul_of_nonneg_right (bound x) (square_nonnegative _)) ih

/-- When a sampled bit was wrong, complement all predictions. -/
def calibrated (correct : A → Int) (test i : A) := correct test * correct i

theorem sampled_margin (xs : List A) (f : A → Int) :
    total xs (fun test => total xs (calibrated f test)) = total xs f * total xs f := by
  change total xs (fun test => total xs (fun i => f test * f i)) = _
  simp only [left_mul,right_mul]

theorem split_sign (x y a b : Bool) :
    ((a ^^ b) == (x ^^ y)) = ((a == x) == (b == y)) := by
  cases x <;> cases y <;> cases a <;> cases b <;> decide

/-- Counting mass of small error masks using the largest atom. -/
theorem largest_atom (xs : List A) (w : A → Nat) (m : Nat) (cap : ∀ x, w x ≤ m) :
    (xs.map w).sum ≤ xs.length * m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ m]
    exact Nat.add_le_add (cap x) ih

#print axioms perm_total
#print axioms right_mul
#print axioms split_coefficient
#print axioms fourth
#print axioms sampled_margin
#print axioms split_sign
#print axioms largest_atom
end Bit139
