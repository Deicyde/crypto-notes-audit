import Std

/-! Two three-dimensional covers, the paper's integer coin masses,
    and the conditioning calculation for discarded coordinates. -/
namespace Planes217
abbrev Vertex := Fin 8
abbrev Axis := Fin 3
abbrev Index := Fin 5
abbrev Family := Index → Vertex → Int

def bit (v : Vertex) (i : Nat) : Int := (v.val.testBit i).toNat

def flip (v : Vertex) (i : Axis) : Vertex :=
  ⟨(v.val ^^^ (2^i.val)) % 8, Nat.mod_lt _ (by decide)⟩

def bisectors (g : Index) (v : Vertex) : Int :=
  if g.val < 3 then 2 * bit v g.val - 1 else 0

def tied (g : Index) (v : Vertex) : Int :=
  let x := bit v 0
  let y := bit v 1
  match g.val with
  | 0 => x - 2*y
  | 1 => 1 - y - 2*x
  | 2 => 1 - x - 2*(1-y)
  | 3 => y - 2*(1-x)
  | _ => 2 * bit v 2 - 1

def cut (F : Family) (x : Vertex) (i : Axis) (g : Index) : Nat :=
  if F g x * F g (flip x i) < 0 then 1 else 0

def count (f : Index → Nat) : Nat := f 0 + f 1 + f 2 + f 3 + f 4

theorem both_cover_once : ∀ x i,
    count (cut bisectors x i) = 1 ∧ count (cut tied x i) = 1 := by decide +kernel

theorem essential : ∀ g, ∃ x i, cut tied x i g = 1 := by decide +kernel

theorem every_vertex_tied : ∀ v, ∃ g, tied g v = 0 := by decide +kernel

def product (F : Family) (k : Index → Nat) (v : Vertex) :=
  F 0 v ^ k 0 * F 1 v ^ k 1 * F 2 v ^ k 2 * F 3 v ^ k 3 * F 4 v ^ k 4

theorem cube_zero (k : Index → Nat) (h : ∀ g, 0 < k g) (v : Vertex) :
    product tied k v = 0 := by
  obtain ⟨g, z⟩ := every_vertex_tied v
  have e : tied g v ^ k g = 0 := by rw [z, Int.zero_pow (by have := h g; omega)]
  have all : ∀ i : Index, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide +kernel
  rcases all g with rfl | rfl | rfl | rfl | rfl <;> simp [product, e]

open Lean.Grind
variable {R : Type} [CommRing R]

/-- The identity holds in any commutative ring, including a polynomial
    ring with x,y,z its three independent indeterminates. -/
theorem formal_zero (k : Index → Nat) (h : 0 < k 3 ∨ 0 < k 4) (x y z : R) :
    (2*x-1)^k 0 * (2*y-1)^k 1 * (2*z-1)^k 2 * (0:R)^k 3 * (0:R)^k 4 = 0 := by
  have vanish (a : Nat) (ha : 0 < a) : (0:R)^a = 0 := by
    cases a with
    | zero => omega
    | succ t => rw [Semiring.pow_succ, Semiring.mul_zero]
  rcases h with h | h
  · rw [vanish _ h, Semiring.mul_zero, Semiring.zero_mul]
  · rw [vanish _ h, Semiring.mul_zero]

/-- Numerator of a height-A coin probability, over 2^A. -/
def coin (A : Nat) : Nat → Nat
  | 0 => 1
  | i+1 => if i < A then 2^i else 0

theorem lower_coin (A i : Nat) : coin A (i+1) ≤ 2 * coin A i := by
  cases i with
  | zero => simp only [coin]; split <;> decide
  | succ i =>
    simp only [coin]
    split
    · next h => rw [ite_eq_left (by omega), Nat.pow_succ, Nat.mul_comm]; exact Nat.le_refl _
    · exact Nat.zero_le _

def total (f : Nat → Nat) (A : Nat) := ((List.range (A+1)).map f).sum

theorem coins :
    2^8 < 64*5 ∧ 64*5 ≤ 2^9 ∧ total (coin 9) 9 = 512 ∧
    total (fun j => j * coin 9 j) 9 = 4097 ∧ coin 9 0 = 1 ∧
    63 * 512^5 ≤ 64 * 511^5 := by decide +kernel

/-- The two upper estimates for 49 times the mean degree are both
    below the three directions sliced at every vertex. -/
theorem strict_gaps :
    49 * (3 * (512^5 - 511^5)) < 3 * 512^5 ∧
    49 * (3 * 4097) < 3 * 512^3 ∧
    49 * 27 < 3 * 512^2 := by decide +kernel

/-- A 127/128 mixture of two independent height-eight coins and a
    1/128 atom at (10,0). All masses are over 128 * 256^2. -/
def joint (i j : Nat) :=
  127 * coin 8 i * coin 8 j + if i = 10 ∧ j = 0 then 256^2 else 0

theorem joint_lowers (i j : Nat) :
    joint (i+1) (j+1) ≤ 2 * joint i (j+1) ∧
    joint (i+1) (j+1) ≤ 2 * joint (i+1) j := by
  have hi := Nat.mul_le_mul_right (coin 8 (j+1)) (Nat.mul_le_mul_left 127 (lower_coin 8 i))
  have hj := Nat.mul_le_mul_left (127 * coin 8 (i+1)) (lower_coin 8 j)
  simp only [joint, Nat.succ_ne_zero, and_false, ↓reduceIte, Nat.add_zero]
  constructor
  · apply Nat.le_trans hi
    apply Nat.le_of_eq
    grind
  · apply Nat.le_trans hj
    rw [← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc]
    omega

def margin (i : Nat) := total (joint i) 8

def restricted (i : Nat) := total (fun j => joint i (j+1)) 7

theorem bad_margin :
    total margin 10 = 128 * 256^2 ∧
    63 * (128 * 256^2) ≤ 64 * total (fun i => restricted (i+1)) 9 ∧
    margin 10 > 2 * margin 9 ∧ restricted 10 = 0 ∧ restricted 9 = 0 := by
  decide +kernel

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

def mass {α : Type} (w : α → R) : List α → R
  | [] => 0
  | d :: ds => w d + mass w ds

omit [Std.LawfulOrderLT R] in
/-- For a positive retained vector and its predecessor, sum only over
    discarded vectors on which all discarded exponents are positive. -/
theorem restricted_shift {α : Type} (w pred : α → R) (ds : List α)
    (h : ∀ d ∈ ds, w d ≤ 2 * pred d) : mass w ds ≤ 2 * mass pred ds := by
  induction ds with
  | nil => rw [mass, mass, Semiring.mul_zero]; exact Std.le_refl _
  | cons d ds ih =>
    rw [mass, mass, Semiring.left_distrib]
    exact OrderedAdd.add_le_add (h d (by simp)) (ih (fun a ha => h a (by simp [ha])))

/-- r = minimum cut count, p = original all-positive probability,
    q = probability the discarded exponents are positive, c = original
    expected retained exponent cost. Bars are conditional quantities. -/
theorem cancel (r p q c pbar cbar : R) (hr : 0 ≤ r) (hq : 0 ≤ q)
    (positive : 63 ≤ 64*p) (ident : q*pbar = p) (cost : q*cbar ≤ c)
    (bound : pbar*r ≤ 48*cbar) : r ≤ 49*c := by
  have u := OrderedRing.mul_le_mul_of_nonneg_left bound hq
  have v := OrderedRing.mul_le_mul_of_nonneg_right positive hr
  have a : q*(pbar*r) = p*r := by rw [← Semiring.mul_assoc, ident]
  have b : q*(48*cbar) = 48*(q*cbar) := by grind
  have d : (64*p)*r = 64*(p*r) := by rw [Semiring.mul_assoc]
  grind

#print axioms both_cover_once
#print axioms essential
#print axioms every_vertex_tied
#print axioms cube_zero
#print axioms formal_zero
#print axioms lower_coin
#print axioms coins
#print axioms strict_gaps
#print axioms joint_lowers
#print axioms bad_margin
#print axioms restricted_shift
#print axioms cancel
end Planes217
