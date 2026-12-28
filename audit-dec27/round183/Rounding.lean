import Std

/-! Integer rounding at a fixed margin and the resulting cleared-denominator
bounds. Algebraic equalities take place in a linearly ordered commutative ring. -/
namespace Round183

/-- For 0 < a ≤ b, this is ceil(8b/a), including the divisible case. -/
def index (a b : Nat) : Nat := (8*b + (a-1))/a

theorem ceiling {a b : Nat} (ha : 0 < a) (cap : a ≤ b) :
    8 ≤ index a b ∧ 8*b ≤ index a b * a ∧ index a b * a < 8*b+a := by
  have hi : index a b * a ≤ 8*b + (a-1) := Nat.div_mul_le_self _ _
  have lo : 8*b + (a-1) < a * (index a b + 1) := Nat.lt_mul_div_succ _ ha
  rw [Nat.mul_comm a, Nat.add_mul (index a b) 1 a,Nat.one_mul] at lo
  refine ⟨Nat.le_of_mul_le_mul_right ?_ ha, by omega, by omega⟩
  omega

/-- The q^4 comparison raised to the numerator of the margin, so the
exponents here are all natural numbers. -/
theorem exponential {a b : Nat} (ha : 0 < a) (cap : a ≤ b) :
    let q := 2 ^ index a b
    2 ^ (32*b) ≤ (q^4)^a ∧ (q^4)^a < 16^a * 2 ^ (32*b) := by
  obtain ⟨_,lo,hi⟩ := ceiling ha cap
  dsimp only
  have left : 32*b ≤ (index a b * 4)*a := by
    rw [Nat.mul_right_comm]
    omega
  have right : (index a b * 4)*a < 4*a + 32*b := by
    rw [Nat.mul_right_comm]
    omega
  have e : 16^a * 2 ^ (32*b) = 2 ^ (4*a+32*b) := by
    rw [Nat.pow_add,Nat.pow_mul 2 4 a]
  rw [e, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.mul_assoc]
  exact ⟨Nat.pow_le_pow_right (by decide) left, Nat.pow_lt_pow_right (by decide) right⟩

/-- Colors use the floor. At an integral boundary, a distance equal to
that floor is excluded from the strict neighbor test. -/
theorem radius (m d t : Nat) (pos : 0 < d) :
    let h := 2*m/d
    d*h ≤ 2*m ∧ 2*m < d*(h+1) ∧
      (d*t < 2*m ↔ t ≤ h ∧ (t < h ∨ 2*m % d ≠ 0)) := by
  have lo := Nat.mod_add_div (2*m) d
  have hi := Nat.lt_mul_div_succ (2*m) pos
  dsimp only
  refine ⟨by omega,hi,?_⟩
  rcases Nat.lt_trichotomy t (2*m/d) with lt | eq | gt
  · have := Nat.mul_lt_mul_of_pos_left lt pos
    omega
  · subst t
    omega
  · have : d*(2*m/d+1) ≤ d*t := Nat.mul_le_mul_left _ gt
    omega

/-- Natural subtraction occurs in both directions so the lower tail
is retained as well as the upper tail. -/
theorem two_tails (a b m d : Nat) :
    6*m ≤ d * ((a-b) + (b-a)) ↔ d*a+6*m ≤ d*b ∨ d*b+6*m ≤ d*a := by
  rw [Nat.mul_add,Nat.mul_sub,Nat.mul_sub]
  omega

open Std Lean.Grind
variable {A : Type} [CommRing A] [LE A] [LT A] [IsLinearOrder A]
  [LawfulOrderLT A] [OrderedRing A]

/-- d = ceil(8/g), dδ = 4 and 2κ = δ. The choice satisfies both paper bounds. -/
theorem admissible {g d δ κ : A} (cap : g ≤ 1) (pos : 0 < d)
    (lo : 8 ≤ d*g) (hi : d*g < 8+g) (side : d*δ = 4) (half : 2*κ = δ) :
    8 ≤ d ∧ 0 < δ ∧ δ < 1 ∧ g ≤ 3*δ ∧ 2*δ ≤ g ∧ d*κ = 2 ∧ d*g < 9 := by
  have := OrderedRing.mul_le_mul_of_nonneg_left cap (show 0 ≤ d by grind)
  have width := congrArg (fun x => d*x) half
  have cancel (x y : A) (le : d*x ≤ d*y) : x ≤ y := by
    by_cases h : x ≤ y
    · exact h
    · have := OrderedRing.mul_lt_mul_of_pos_left (show y < x by grind) pos
      grind
  have low := cancel g (3*δ) (by grind)
  have high := cancel (2*δ) g (by grind)
  have positive : 0 < δ := by
    by_cases z : 0 < δ
    · exact z
    · have := OrderedRing.mul_le_mul_of_nonneg_left (show δ ≤ 0 by grind) (show 0 ≤ d by grind)
      grind
  grind

/-- D is the squared distance. Clear the fractions in the two tests.
In the neighbor test one must also require distinct points. -/
theorem comparisons {D m d q κ μ : A} (hd : 0 < d) (width : d*κ = 2)
    (mean : 6*μ = q^2-1) :
    (D < κ*m ↔ d*D < 2*m) ∧
    ((κ*m ≤ 2*(μ*m-D) ∨ κ*m ≤ 2*(D-μ*m)) ↔
      d*(6*D)+6*m ≤ d*((q^2-1)*m) ∨ d*((q^2-1)*m)+6*m ≤ d*(6*D)) := by
  have low (x y : A) (p : 0 < x) : (y < 0 ↔ x*y < 0) := by
    constructor
    · intro h
      have := OrderedRing.mul_lt_mul_of_pos_left h p
      grind
    · intro h
      by_cases h' : y < 0
      · exact h'
      · have := OrderedRing.mul_nonneg (show 0 ≤ x by grind) (show 0 ≤ y by grind)
        grind
  have w := congrArg (fun x => m*x) width
  have u := congrArg (fun x => d*m*x) mean
  refine ⟨?_, or_congr ?_ ?_⟩
  · have := low d (D-κ*m) hd
    grind
  · have := low (3*d) (2*(μ*m-D)-κ*m) (by grind)
    grind
  · have := low (3*d) (2*(D-μ*m)-κ*m) (by grind)
    grind

/-- l = log 2 and Q = q^4. This derives the graph saving from the
paper's rate after substituting log q = d*l. -/
theorem saving {s η g d l Q κ : A} (width : d*κ = 2)
    (rate : η*(2*Q*(d*l)) = κ^2) (half : 2*s = η*g) :
    s*(d^3*Q*l) = g := by
  have w := congrArg (fun x => x^2) width
  have r := congrArg (fun x => d^2*g*x) rate
  have h := congrArg (fun x => d^3*Q*l*x) half
  have t := congrArg (fun x => g*x) w
  grind

theorem cube {z : A} (lo : 8 ≤ z) (hi : z ≤ 9) : 512 ≤ z^3 ∧ z^3 ≤ 729 := by
  have pos : 0 ≤ z := by grind
  have a := OrderedRing.mul_le_mul_of_nonneg_left lo pos
  have b := OrderedRing.mul_le_mul_of_nonneg_left hi pos
  have c := OrderedRing.mul_le_mul_of_nonneg_left a pos
  have e := OrderedRing.mul_le_mul_of_nonneg_left b pos
  grind

/-- u = 2^(32/g) and Q = q^4. The inequalities are for the graph saving. -/
theorem bounds {s g d l Q u : A} (lo : 8 ≤ d*g) (hi : d*g ≤ 9)
    (pos : 0 ≤ u) (qlo : u ≤ Q) (qhi : Q ≤ 16*u) (sign : 0 ≤ s*l)
    (eq : s*(d^3*Q*l) = g) :
    512*s*l*u ≤ g^4 ∧ g^4 ≤ 11664*s*l*u := by
  obtain ⟨c,e⟩ := cube lo hi
  have a := OrderedRing.mul_le_mul_of_nonneg_left c (show 0 ≤ Q by grind)
  have b := OrderedRing.mul_le_mul_of_nonneg_left e (show 0 ≤ Q by grind)
  have left := OrderedRing.mul_le_mul_of_nonneg_left
    (show 512*u ≤ Q*(d*g)^3 by grind) sign
  have right := OrderedRing.mul_le_mul_of_nonneg_left
    (show Q*(d*g)^3 ≤ 11664*u by grind) sign
  have id := congrArg (fun x => g^3*x) eq
  grind

#print axioms index
#print axioms ceiling
#print axioms exponential
#print axioms radius
#print axioms two_tails
#print axioms admissible
#print axioms comparisons
#print axioms saving
#print axioms cube
#print axioms bounds

end Round183
