import Std

/-! A finite incidence bound with exceptional pairs of rows. Counts are
over list positions, including repetitions. No symmetry is required. -/

namespace Robust184
variable {X Y : Type}

private def totalOn (xs : List X) (f : X → Nat) : Nat := (xs.map f).sum

private theorem sum_eq (xs : List X) {f g : X → Nat} (h : ∀ x, f x = g x) :
    totalOn xs f = totalOn xs g := by rw [funext h]

private theorem sum_le (xs : List X) {f g : X → Nat} (h : ∀ x, f x ≤ g x) :
    totalOn xs f ≤ totalOn xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (h x) ih

private theorem sum_add (xs : List X) (f g : X → Nat) :
    totalOn xs (fun x => f x + g x) = totalOn xs f + totalOn xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change f x + g x + totalOn xs _ = (f x + totalOn xs f) + (g x + totalOn xs g)
    omega

private theorem sum_mul (xs : List X) (f : X → Nat) (k : Nat) :
    totalOn xs (fun x => f x * k) = totalOn xs f * k := by
  induction xs with
  | nil => simp [totalOn]
  | cons x xs ih =>
    change f x * k + totalOn xs _ = (f x + totalOn xs f) * k
    rw [Nat.add_mul,ih]

private theorem sum_square (xs : List X) (f : X → Nat) :
    (totalOn xs f)^2 = totalOn xs (fun x => totalOn xs (fun z => f x * f z)) := by
  rw [Nat.pow_two,← sum_mul]
  apply sum_eq
  intro x
  rw [Nat.mul_comm,← sum_mul]
  exact sum_eq _ fun z => Nat.mul_comm _ _

private theorem exchange (xs : List X) (ys : List Y) (f : X → Y → Nat) :
    totalOn xs (fun x => totalOn ys (f x)) = totalOn ys (fun y => totalOn xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    change 0 = totalOn ys (fun _ => 0)
    induction ys with
    | nil => rfl
    | cons y ys ih => exact (Nat.zero_add _).trans ih.symm |>.symm
  | cons x xs ih =>
    change totalOn ys (f x) + totalOn xs (fun i => totalOn ys (f i)) =
      totalOn ys (fun y => f x y + totalOn xs (fun i => f i y))
    rw [sum_add,ih]

/-- Sum an affine upper bound without dividing any of the counts. -/
private theorem sum_bound (xs : List X) (f g : X → Nat) (q a b : Nat)
    (bound : ∀ x ∈ xs, q*f x ≤ a + b*g x) :
    q*totalOn xs f ≤ xs.length*a + b*totalOn xs g := by
  induction xs with
  | nil => simp [totalOn]
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp bound
    have rest := ih tail
    change q*(f x + totalOn xs f) ≤ (xs.length+1)*a + b*(g x + totalOn xs g)
    rw [Nat.mul_add,Nat.succ_mul,Nat.mul_add]
    omega

private theorem two_terms (a b : Nat) : a*b + b*a ≤ a^2 + b^2 := by
  rcases Nat.le_total a b with h | h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.pow_two,Nat.mul_add,Nat.add_mul]
    omega
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.pow_two,Nat.mul_add,Nat.add_mul]
    omega

private theorem cross (a : Nat) (xs : List X) (f : X → Nat) :
    a * totalOn xs f + totalOn xs f * a ≤ xs.length * a^2 + totalOn xs (fun x => (f x)^2) := by
  induction xs with
  | nil => simp [totalOn]
  | cons x xs ih =>
    have head := two_terms a (f x)
    change a*(f x + totalOn xs f) + (f x + totalOn xs f)*a ≤
      (xs.length+1)*a^2 + ((f x)^2 + totalOn xs (fun z => (f z)^2))
    rw [Nat.mul_add,Nat.add_mul,Nat.succ_mul]
    omega

theorem incidence_cauchy (xs : List X) (f : X → Nat) :
    (xs.map f).sum^2 ≤ xs.length * (xs.map (fun x => (f x)^2)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have step := cross (f x) xs f
    unfold totalOn at step
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,
      Nat.mul_add,Nat.pow_two (f x + _),Nat.add_mul,Nat.mul_add,Nat.mul_add,
      ← Nat.pow_two (f x),← Nat.pow_two (xs.map f).sum]
    omega

/-- Number of columns on which the given row succeeds. -/
def rowCount (C : List Y) (success : X → Y → Bool) (x : X) : Nat :=
  (C.map fun y => (success x y).toNat).sum

/-- Number of columns on which both rows succeed. -/
def jointCount (C : List Y) (success : X → Y → Bool) (x z : X) : Nat :=
  (C.map fun y => (success x y).toNat * (success z y).toNat).sum

def successes (R : List X) (C : List Y) (success : X → Y → Bool) : Nat :=
  (R.map (rowCount C success)).sum

private theorem joint_le (C : List Y) (s : X → Y → Bool) (x z : X) :
    jointCount C s x z ≤ rowCount C s x := by
  unfold jointCount rowCount
  apply sum_le
  intro y
  cases s x y <;> cases s z y <;> decide

/-- The second moment of the column counts counts ordered row pairs. -/
theorem incidence_double_count (R : List X) (C : List Y) (s : X → Y → Bool) :
    (C.map fun y => (rowCount R (fun j i => s i j) y)^2).sum =
      (R.map fun x => (R.map (jointCount C s x)).sum).sum := by
  let a : Y → X → Nat := fun y x => (s x y).toNat
  calc
    _ = totalOn C (fun y => totalOn R (fun x => totalOn R (fun z => a y x * a y z))) :=
      sum_eq C (f := fun y => (totalOn R (a y))^2) fun y => sum_square R (a y)
    _ = totalOn R (fun x => totalOn C (fun y => totalOn R (fun z => a y x * a y z))) :=
      exchange C R (fun y x => totalOn R (fun z => a y x * a y z))
    _ = _ := sum_eq R fun x => exchange C R (fun y z => a y x * a y z)

private theorem pair_bound (R : List X) (C : List Y) (s : X → Y → Bool) (rel : X → X → Bool)
    (q N : Nat) (nr : R.length = N)
    (few : ∀ x ∈ R, q * rowCount R rel x ≤ 4*N)
    (joint : ∀ x ∈ R, ∀ z ∈ R, rel x z = false → q * jointCount C s x z ≤ 4*N) :
    q * (R.map fun x => (R.map (jointCount C s x)).sum).sum ≤
      N*(N*(4*N)) + (4*N)*successes R C s := by
  have perRow (x : X) (hx : x ∈ R) :
      q * totalOn R (jointCount C s x) ≤ N*(4*N) + (4*N)*rowCount C s x := by
    have each (z : X) (hz : z ∈ R) :
        q * jointCount C s x z ≤ 4*N + (q*rowCount C s x)*(rel x z).toNat := by
      cases e : rel x z with
      | false => simpa only [Bool.toNat_false,Nat.mul_zero,Nat.add_zero] using joint x hx z hz e
      | true =>
        rw [Bool.toNat_true,Nat.mul_one]
        exact Nat.le_trans (Nat.mul_le_mul_left q (joint_le C s x z)) (Nat.le_add_left _ _)
    have sum := sum_bound R (jointCount C s x) (fun z => (rel x z).toNat) q (4*N) (q*rowCount C s x) each
    rw [nr,Nat.mul_right_comm q] at sum
    exact Nat.le_trans sum (Nat.add_le_add_left (Nat.mul_le_mul_right _ (few x hx)) _)
  have sum := sum_bound R (fun x => totalOn R (jointCount C s x)) (rowCount C s)
    q (N*(4*N)) (4*N) perRow
  rw [nr] at sum
  exact sum

/-- A related row counts even when it equals the chosen row. All bounds
use integer cross multiplication, so no rounding is required. -/
theorem incidence_count (R : List X) (C : List Y) (s : X → Y → Bool) (rel : X → X → Bool)
    (q N : Nat) (nr : R.length = N) (nc : C.length = N)
    (few : ∀ x ∈ R, q * rowCount R rel x ≤ 4*N)
    (joint : ∀ x ∈ R, ∀ z ∈ R, rel x z = false → q * jointCount C s x z ≤ 4*N) :
    q * (successes R C s)^2 ≤ 4*N^4 + 4*successes R C s*N^2 := by
  have first : successes R C s = (C.map (rowCount R (fun y x => s x y))).sum :=
    exchange R C (fun x y => (s x y).toNat)
  have cs := incidence_cauchy C (rowCount R (fun y x => s x y))
  rw [← first,nc,incidence_double_count R C s] at cs
  have pairs := pair_bound R C s rel q N nr few joint
  exact Nat.le_trans (Nat.mul_le_mul_left q cs) (by
    rw [Nat.mul_left_comm q N]
    exact Nat.le_trans (Nat.mul_le_mul_left N pairs) (by grind))

#print axioms incidence_cauchy
#print axioms incidence_double_count
#print axioms incidence_count

end Robust184
