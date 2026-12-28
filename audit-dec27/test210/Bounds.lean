import Correct

/-! A general quadratic lower bound, sharp through second order over F₂.
The induction does not need pairwise-independence assumptions as inputs. -/
namespace Test210
open Lean.Grind
variable {G A : Type} [IntModule G] [IntModule A] [DecidableEq A]
variable (X : List G) (f : G → A)

def wt := dist X f (fun _ => 0)

theorem diff_bit (u v : A) : neBit (u-v) 0 = neBit u v := by
  unfold neBit
  split <;> split <;> grind

theorem wt_upper (uniform : Uniform X) (a : G) :
    wt X (D a f) ≤ 2 * wt X f := by
  have le (x : G) : neBit (D a f x) 0 ≤ neBit (f (x+a)) 0 + neBit (f x) 0 := by
    unfold D
    rw [diff_bit,show neBit (f x) 0 = neBit 0 (f x) by unfold neBit; split <;> split <;> grind]
    exact tri _ _ _
  have t := mono X le
  rw [plus,uniform a (fun x => neBit (f x) 0)] at t
  rw [Nat.two_mul]
  exact t

theorem wt_lower (uniform : Uniform X) :
    2 * X.length * wt X f ≤ mass X (fun a => wt X (D a f)) + 2 * (wt X f)^2 := by
  have le (x y : G) : neBit (f x) 0 + neBit (f y) 0 ≤
      neBit (f y) (f x) + 2 * (neBit (f x) 0 * neBit (f y) 0) := by
    unfold neBit
    split <;> split <;> split <;> grind
  have h := mono X fun x => mono X (le x)
  simp only [plus,const,scale] at h
  have e : mass X (fun a => wt X (D a f)) =
      mass X (fun x => mass X (fun y => neBit (f y) (f x))) := by
    unfold wt dist D
    rw [exchange]
    apply replace
    intro x
    refine Eq.trans ?_ (uniform x (fun y => neBit (f y) (f x)))
    apply replace
    intro a
    rw [diff_bit,show x+a = a+x by grind]
  rw [e]
  unfold wt dist
  have flip : ∀ x, neBit (f x) 0 * mass X (fun y => neBit (f y) 0) =
      mass X (fun y => neBit (f y) 0) * neBit (f x) 0 := fun _ => Nat.mul_comm _ _
  simp only [flip,scale] at h
  grind

def penalty : Nat → Nat
  | 0 => 0
  | k+1 => 4 * penalty k + 2^(k+1)

theorem combine (t W N b Z S B c : Nat)
    (lower : t * W * N * Z ≤ N * B + c * W * S)
    (support : 2 * N * b ≤ Z + 2 * b^2)
    (squares : S ≤ 4 * N * b^2) :
    (t*2) * (W*N) * N * b ≤ N*B + (4*c + t*2) * (W*N) * b^2 := by
  calc
    _ = t * W * N * (2*N*b) := by grind
    _ ≤ t * W * N * (Z + 2 * b^2) := Nat.mul_le_mul_left _ support
    _ = t * W * N * Z + t * W * N * (2*b^2) := by rw [Nat.mul_add]
    _ ≤ (N*B+c*W*S) + t * W * N * (2*b^2) := Nat.add_le_add lower (Nat.le_refl _)
    _ ≤ (N*B+c*W*(4*N*b^2)) + t*W*N*(2*b^2) :=
      Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left _ squares)) (Nat.le_refl _)
    _ = _ := by grind

theorem lower (uniform : Uniform X) (k : Nat) :
    2^k * X.length^k * X.length * wt X f ≤
      X.length * rejects X k f + penalty k * X.length^k * (wt X f)^2 := by
  induction k generalizing f with
  | zero =>
    have e : rejects X 0 f = wt X f := by
      unfold rejects errors wt dist
      apply replace
      intro x
      exact Nat.add_zero _
    simp [e,penalty]
  | succ k ih =>
    have l := mono X (fun a => ih (D a f))
    rw [scale,plus,scale,scale,← more_rejects] at l
    have u := mono X fun a => Nat.pow_le_pow_left (wt_upper X f uniform a) 2
    rw [const] at u
    rw [penalty,Nat.pow_succ,Nat.pow_succ]
    exact combine _ _ _ _ _ _ _ _ l (wt_lower X f uniform)
      (Nat.le_trans u (Nat.le_of_eq (by grind)))

theorem upper (uniform : Uniform X) (k : Nat) :
    rejects X k f ≤ 2^k * X.length^k * wt X f := by
  induction k generalizing f with
  | zero =>
    simp only [rejects,wt,dist,Nat.pow_zero,Nat.mul_one,Nat.one_mul]
    apply mono
    intro x
    exact Nat.le_of_eq (Nat.add_zero _)
  | succ k ih =>
    have u := mono X (fun a => Nat.le_trans (ih (D a f))
      (Nat.mul_le_mul_left _ (wt_upper X f uniform a)))
    rw [const,← more_rejects] at u
    rw [Nat.pow_succ,Nat.pow_succ]
    exact Nat.le_trans u (Nat.le_of_eq (by grind))

#print axioms diff_bit
#print axioms wt_upper
#print axioms wt_lower
#print axioms combine
#print axioms lower
#print axioms upper
end Test210
