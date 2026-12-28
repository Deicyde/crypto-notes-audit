import Std

namespace Bit139
variable {A B : Type}

def shear (shift : A → A) (test : A → Bool) (x : A) : A :=
  if test x then shift x else x

theorem involution (s : A → A) (v : A → Bool)
    (undo : ∀ x, s (s x) = x) (same : ∀ x, v (s x) = v x) (x : A) :
    shear s v (shear s v x) = x := by
  by_cases h : v x <;> simp [shear,h,same,undo]

theorem moved (s : A → A) (v : A → Bool)
    (undo : ∀ x, s (s x) = x) (same : ∀ x, v (s x) = v x) (C : A → B)
    (x : A) (diff : C (shear s v x) ≠ C x) :
    v x = true ∧ C (shear s v (s x)) ≠ C (s x) := by
  cases h : v x
  · simp [shear,h] at diff
  · simp only [shear,h,same,undo,ite_true] at diff ⊢
    exact ⟨True.intro,Ne.symm diff⟩

def hits (xs : List A) (p : A → Bool) : Nat := (xs.filter p).length

theorem cover (xs : List A) (p q : A → Bool)
    (h : ∀ z, p z = true ∨ q z = true) :
    xs.length ≤ hits xs p + hits xs q := by
  induction xs with
  | nil => simp
  | cons z xs ih =>
    have := h z
    simp only [hits, List.filter_cons, List.length_cons] at *
    cases e : p z <;> cases f : q z <;> simp [e,f] at * <;> omega

/-- The type A here consists of the nonzero points. -/
theorem many_moves (xs : List A) (C : A → B) (x y : A) (h : C x ≠ C y)
    (p q : A → Bool) (a : ∀ z, C x ≠ C z → p z = true)
    (b : ∀ z, C y ≠ C z → q z = true)
    (k : Nat) (hx : hits xs p ≤ k) (hy : hits xs q ≤ k) :
    xs.length ≤ 2*k := by
  have both (z : A) : p z = true ∨ q z = true := by
    by_cases e : C x = C z
    · exact .inr (b z (fun f => h (e.trans f.symm)))
    · exact .inl (a z e)
  have := cover xs p q both
  omega

def total (xs : List A) (f : A → Int) : Int := (xs.map f).sum

theorem add (xs : List A) (f g : A → Int) :
    total xs (fun i => f i + g i) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    omega

theorem left_mul (xs : List A) (r : Int) (f : A → Int) :
    total xs (fun i => r * f i) = r * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons,Int.mul_add] at *
    rw [ih]

theorem interchange (xs : List A) (ys : List B) (f : A → B → Int) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih => simpa [total] using ih
  | cons x xs ih =>
    change total ys (f x) + total xs (fun i => total ys (f i)) =
      total ys (fun y => f x y + total xs (fun i => f i y))
    rw [ih,add]

theorem constant (xs : List A) (r : Int) :
    total xs (fun _ => r) = (xs.length : Int) * r := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons,List.length_cons,Int.natCast_add,
      Int.natCast_one,Int.add_mul,Int.one_mul] at *
    omega

/-- Let A index exactly the changed points and B all possible normals. -/
theorem energy (ds : List A) (vs : List B) (e : B → A → Int)
    (ortho : ∀ x, total ds (fun y => total vs (fun v => e v x * e v y)) = vs.length) :
    total vs (fun v => total ds (e v) * total ds (e v)) =
      (ds.length : Int) * vs.length := by
  have inner (v : B) :
      total ds (e v) * total ds (e v) =
        total ds (fun x => total ds (fun y => e v x * e v y)) := by
    simp only [left_mul]
    rw [show (fun x => e v x * total ds (e v)) =
      (fun x => total ds (e v) * e v x) from funext (fun _ => Int.mul_comm _ _), left_mul]
  simp only [inner]
  rw [interchange vs ds]
  have row (x : A) :
      total vs (fun v => total ds (fun y => e v x * e v y)) = vs.length := by
    rw [interchange vs ds]
    exact ortho x
  simp only [row,constant]

theorem mass (xs : List A) (p : A → Bool) (f : A → Int) (r : Int)
    (pos : ∀ i, 0 ≤ f i) (high : ∀ i, p i = true → r ≤ f i) :
    (hits xs p : Int) * r ≤ total xs f := by
  induction xs with
  | nil => simp [hits,total]
  | cons x xs ih =>
    simp only [hits, total, List.map_cons, List.sum_cons, List.filter_cons] at *
    cases e : p x
    · have := pos x
      simp only [Bool.false_eq_true,ite_false]
      omega
    · have := high x e
      simp only [ite_true,List.length_cons,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
      omega

theorem square_nonnegative (s : Int) : 0 ≤ s*s := by
  by_cases h : 0 ≤ s
  · exact Int.mul_nonneg h h
  · have neg : 0 ≤ -s := by omega
    simpa only [Int.neg_mul_neg] using Int.mul_nonneg neg neg

theorem few_normals (ds : List A) (vs : List B) (e : B → A → Int) (p : B → Bool)
    (nonempty : 0 < ds.length)
    (ortho : ∀ x, total ds (fun y => total vs (fun v => e v x * e v y)) = vs.length)
    (hit : ∀ v, p v = true → total ds (e v) = -(ds.length : Int)) :
    hits vs p * ds.length ≤ vs.length := by
  have h := mass vs p (fun v => total ds (e v) * total ds (e v))
    ((ds.length : Int) * ds.length) (fun _ => square_nonnegative _)
    (fun v hv => by rw [hit v hv, Int.neg_mul_neg]; exact Int.le_refl _)
  rw [energy ds vs e ortho, ← Int.mul_assoc, Int.mul_comm (ds.length : Int) (vs.length : Int)] at h
  have t := Int.le_of_mul_le_mul_right h (show (0:Int) < ds.length by omega)
  rw [← Int.natCast_mul] at t
  omega

#print axioms involution
#print axioms moved
#print axioms cover
#print axioms many_moves
#print axioms add
#print axioms left_mul
#print axioms interchange
#print axioms constant
#print axioms energy
#print axioms mass
#print axioms square_nonnegative
#print axioms few_normals
end Bit139
