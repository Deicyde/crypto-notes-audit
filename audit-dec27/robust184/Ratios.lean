import Std
/-!
In characteristic two the two verifier expressions agree precisely when
  alpha(x,y) a(x) b(y) = lam(x,y) a(x) + F(x,y).
Here the third block and third value are fixed. The lemmas below use only
the displayed equalities and nonvanishing conditions, so work over a field
without any further characteristic assumption.
-/
namespace Robust184
variable {X K : Type} [Lean.Grind.Field K]

structure Slice (X K : Type) [Lean.Grind.Field K] where
  b : X
  c : X
  o : X
  alpha : X → X → K
  lam : X → X → K
  F : X → X → K
  a : X → K
  lc : ∀ x, lam x c = 0
  lb : ∀ y, lam b y = 0
  lcc : ∀ y, lam c y = 0
  fb : ∀ y, F b y = 0
  fc : ∀ y, F c y = alpha c y
  ao : alpha o b = 0
  ac : alpha o c = 0
  lo : lam o b ≠ 0
  split : F o c ≠ 0 ∨ ∀ x, F x c = alpha x c

namespace Slice
variable (d : Slice X K)
def P (x y : X) := d.a x * d.alpha x y
def Q (x y : X) := d.lam x y * d.a x + d.F x y
def same (x s : X) := ∀ y, d.P x y * d.Q s y = d.Q x y * d.P s y

theorem common_column {x s y : X} {v : K}
    (hx : d.P x y * v = d.Q x y) (hs : d.P s y * v = d.Q s y) :
    d.P x y * d.Q s y = d.Q x y * d.P s y := by grind

theorem at_c (x : X) : d.Q x d.c = d.F x d.c := by
  unfold Q
  rw [d.lc]
  grind

theorem zero_row {x : X} (hv : d.F x d.c ≠ 0) (ha : d.a x = 0) (v : K) :
    d.P x d.c * v ≠ d.Q x d.c := by
  rw [d.at_c, P, ha]
  grind

/-- R/S represents the row value forced by agreement at the c column.
The polynomials below are used without division, including at zeros of S. -/
def Cross (s : X) (R S : X → K) (x y : X) : Prop :=
  (R x * d.alpha x y) * d.Q s y =
    (d.lam x y * R x + d.F x y * S x) * d.P s y

theorem clear {s x : X} {R S : X → K} (h : d.same x s) (forced : R x = S x * d.a x) :
    ∀ y, d.Cross s R S x y := by
  intro y
  have hy := h y
  change (d.a x * d.alpha x y) * d.Q s y = (d.lam x y * d.a x + d.F x y) * d.P s y at hy
  unfold Cross
  rw [forced]
  grind

theorem forced {x s : X} (h : d.same x s) :
    d.P s d.c * d.F x d.c = (d.Q s d.c * d.alpha x d.c) * d.a x := by
  have hc := h d.c
  rw [d.at_c x] at hc
  change (d.a x * d.alpha x d.c) * d.Q s d.c = d.F x d.c * d.P s d.c at hc
  grind

theorem first_case {s : X} (pc : d.P s d.c ≠ 0) (pb : d.P s d.b ≠ 0)
    (extra : d.F d.o d.c ≠ 0) :
    let R := fun x => d.P s d.c * d.F x d.c
    let S := fun x => d.Q s d.c * d.alpha x d.c
    (∀ x, d.same x s → d.Cross s R S x d.b) ∧ ¬ d.Cross s R S d.o d.b := by
  refine ⟨fun x h => d.clear h (d.forced h) d.b, ?_⟩
  simp only [Cross, d.ao, d.ac]
  have lo := d.lo
  grind

theorem second_case {s y : X} (pc : d.P s d.c ≠ 0) (qc : d.Q s d.c ≠ 0)
    (py : d.P s y ≠ 0) (ab : d.alpha d.b y ≠ 0) (ac : d.alpha d.c y ≠ 0)
    (base : ∀ x, d.F x d.c = d.alpha x d.c) :
    let R := fun _ : X => d.P s d.c
    let S := fun _ : X => d.Q s d.c
    (∀ x, d.alpha x d.c ≠ 0 → d.same x s → d.Cross s R S x y) ∧
    ¬ (d.Cross s R S d.b y ∧ d.Cross s R S d.c y) := by
  constructor
  · intro x nz hx
    have force := d.forced hx
    rw [base] at force
    exact d.clear hx (by grind) y
  · rintro ⟨hb,hc⟩
    simp only [Cross, d.lb, d.fb] at hb
    simp only [Cross, d.lcc, d.fc] at hc
    have zero : d.Q s y = 0 := by grind
    grind

/-- Either a linear or a quadratic identity in the row variable cuts
out every related regular row and fails at some point. -/
theorem separator {s y : X} (pc : d.P s d.c ≠ 0) (pb : d.P s d.b ≠ 0)
    (qc : d.Q s d.c ≠ 0) (py : d.P s y ≠ 0)
    (ab : d.alpha d.b y ≠ 0) (ac : d.alpha d.c y ≠ 0) :
    ∃ (z : X) (R S : X → K),
      ((R = (fun x => d.P s d.c * d.F x d.c) ∧ S = (fun x => d.Q s d.c * d.alpha x d.c)) ∨
       (R = (fun _ => d.P s d.c) ∧ S = (fun _ => d.Q s d.c))) ∧
      (∀ x, d.alpha x d.c ≠ 0 → d.same x s → d.Cross s R S x z) ∧
      ¬ ∀ x, d.Cross s R S x z := by
  rcases d.split with extra | base
  · obtain ⟨h,fail⟩ := d.first_case pc pb extra
    exact ⟨d.b, _, _, Or.inl ⟨rfl,rfl⟩, fun x _ hx => h x hx, fun all => fail (all d.o)⟩
  · obtain ⟨h,fail⟩ := d.second_case pc qc py ab ac base
    exact ⟨y, _, _, Or.inr ⟨rfl,rfl⟩, h, fun all => fail ⟨all d.b,all d.c⟩⟩

#print axioms common_column
#print axioms at_c
#print axioms zero_row
#print axioms clear
#print axioms forced
#print axioms first_case
#print axioms second_case
#print axioms separator
end Slice
end Robust184
