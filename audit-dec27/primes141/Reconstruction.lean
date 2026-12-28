import Std

namespace Prime141
variable {A B : Type}

def total (xs : List A) (w : A → Int) : Int := (xs.map w).sum

theorem add (xs : List A) (f g : A → Int) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    omega

theorem const (xs : List A) (c : Int) : total xs (fun _ => c) = xs.length*c := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons,List.length_cons,Int.natCast_add,
      Int.natCast_one,Int.add_mul,Int.one_mul] at *
    omega

theorem swap (xs : List A) (ds : List B) (w : B → A → Int) :
    total xs (fun x => total ds (fun i => w i x)) = total ds (fun i => total xs (w i)) := by
  induction ds with
  | nil =>
    have e := const xs 0
    simpa [total] using e
  | cons d ds ih =>
    change total xs (fun x => w d x + total ds (fun i => w i x)) =
      total xs (w d) + total ds (fun i => total xs (w i))
    rw [add,ih]

/-- The integer numerator of a local weight. An unanchored direction
    contributes zero. An anchored one contributes p times its indicator minus 1. -/
def numerator (ds : List B) (bias : B → A → Int) (x : A) : Int :=
  1 + total ds (fun i => bias i x)

theorem mass (xs : List A) (ds : List B) (bias : B → A → Int)
    (balanced : ∀ i ∈ ds, total xs (bias i) = 0) :
    total xs (numerator ds bias) = (xs.length : Int) := by
  have z : total ds (fun i => total xs (bias i)) = 0 := by
    induction ds with
    | nil => rfl
    | cons i ds ih =>
      obtain ⟨a,b⟩ := List.forall_mem_cons.mp balanced
      change total xs (bias i) + total ds (fun j => total xs (bias j)) = 0
      rw [a, ih b, Int.zero_add]
  unfold numerator
  rw [add, const, swap, z, Int.add_zero, Int.mul_one]

/-- Order the chosen direction first. The others are balanced inside
    each of its fibers. The first term is constant on the fiber. -/
theorem fiber (xs : List A) (i : B) (ds : List B) (bias : B → A → Int)
    (c : Int) (fixed : ∀ x, bias i x = c)
    (balanced : ∀ j ∈ ds, total xs (bias j) = 0) :
    total xs (numerator (i::ds) bias) = (xs.length : Int)*(1+c) := by
  have e : numerator (i::ds) bias = fun x => numerator ds bias x + c := by
    funext x
    simp only [numerator,total,List.map_cons,List.sum_cons,fixed]
    omega
  rw [e,add,mass xs ds bias balanced,const,Int.mul_add,Int.mul_one]

def dirs (p : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => 1 + p*dirs p d

theorem dirs_count (p d : Nat) : 1 + p*dirs p d = dirs p d + p^d := by
  induction d with
  | zero => simp [dirs]
  | succ d ih =>
    rw [dirs, Nat.pow_succ]
    have h := congrArg (fun v => p*v) ih
    grind

/-- The two incidence identities are integral. No cancellation of p-1
    in the coefficient ring is used. -/
theorem same_point (p d : Nat) :
    1 - (dirs p d : Int) + p * (dirs p d : Int) = ((p^d : Nat) : Int) := by
  have h := congrArg Int.ofNat (dirs_count p d)
  change ((1+p*dirs p d : Nat) : Int) = ((dirs p d + p^d : Nat) : Int) at h
  rw [Int.natCast_add, Int.natCast_add, Int.natCast_mul,Int.natCast_one] at h
  omega

theorem other_point (p d : Nat) :
    1 - (dirs p (d+1) : Int) + p * (dirs p d : Int) = 0 := by
  rw [dirs, Int.natCast_add, Int.natCast_mul,Int.natCast_one]
  omega

#print axioms add
#print axioms const
#print axioms swap
#print axioms mass
#print axioms fiber
#print axioms dirs_count
#print axioms same_point
#print axioms other_point
end Prime141
