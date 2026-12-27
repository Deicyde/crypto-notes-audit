import Std

/- Finite model of multilinear Boolean functions with a degree budget.
   A split lists the two restrictions at the last bit, in order. -/
namespace Audit207

inductive Cube : Nat → Type
| leaf (x : Bool) : Cube 0
| split {n : Nat} (a b : Cube n) : Cube (n + 1)

namespace Cube

def add : {n : Nat} → Cube n → Cube n → Cube n
| _, leaf a, leaf b => leaf (a ^^ b)
| _, split a b, split c d => split (add a c) (add b d)

def dist : {n : Nat} → Cube n → Cube n → Nat
| _, leaf a, leaf b => if a = b then 0 else 1
| _, split a b, split c d => dist a c + dist b d

/-- P(x,t) = A(x) + t * (A(x) + B(x)) over the two-element field. -/
def fits : {n : Nat} → Nat → Cube n → Prop
| _, _, leaf _ => True
| _, 0, split a b => a = b ∧ fits 0 a
| _, d+1, split a b => fits (d+1) a ∧ fits d (add a b)

variable {n d : Nat}

theorem add_dist_le (a b c e : Cube n) :
    dist (add a b) (add c e) ≤ dist a c + dist b e := by
  induction a with
  | leaf a =>
    cases b with | leaf b =>
    cases c with | leaf c =>
    cases e with | leaf e =>
    cases a <;> cases b <;> cases c <;> cases e <;> decide
  | split a a' ih jh =>
    cases b with | split b b' =>
    cases c with | split c c' =>
    cases e with | split e e' =>
    simp only [add,dist]
    have := ih b c e
    have := jh b' c' e'
    omega

theorem same_deriv {a b c e : Cube n} (h : add a b = add c e) :
    dist a c = dist b e := by
  induction a with
  | leaf a =>
    cases b with | leaf b =>
    cases c with | leaf c =>
    cases e with | leaf e =>
    cases a <;> cases b <;> cases c <;> cases e <;> simp_all [add,dist]
  | split a a' ih jh =>
    cases b with | split b b' =>
    cases c with | split c c' =>
    cases e with | split e e' =>
    simp only [add,split.injEq] at h
    simp only [dist,ih h.1,jh h.2]

theorem same_zero {a b : Cube n} (h : dist a b = 0) : a = b := by
  induction a with
  | leaf a =>
    cases b with | leaf b =>
    simp [dist] at h
    exact congrArg leaf h
  | split a a' ih jh =>
    cases b with | split b b' =>
    simp only [dist] at h
    rw [ih (b := b) (by omega),jh (b := b') (by omega)]

theorem dist_refl (a : Cube n) : dist a a = 0 := by
  induction a with
  | leaf x => simp [dist]
  | split x y i j => simp [dist, i, j]

theorem minimum_dist {a b : Cube n} (ha : fits d a) (hb : fits d b) (hne : a ≠ b) :
    2^n ≤ 2^d * dist a b := by
  induction n generalizing d with
  | zero =>
    have hw := Nat.pos_of_ne_zero fun h => hne (same_zero h)
    exact Nat.mul_pos (Nat.pow_pos (by decide)) hw
  | succ k ih =>
    cases b with | split c e =>
    cases a with | split a b =>
    have left (eq : dist a c = dist b e) (ha' : fits d a) (hc' : fits d c) :
        2^(k+1) ≤ 2^d * dist (split a b) (split c e) := by
      have ne : a ≠ c := by
        intro ac
        have h0 : dist a c = 0 := by rw [ac,dist_refl]
        have eb := same_zero (eq.symm.trans h0)
        apply hne
        rw [ac,eb]
      rw [Nat.pow_succ,dist,← eq,Nat.mul_add,Nat.mul_two]
      exact Nat.add_le_add (ih ha' hc' ne) (ih ha' hc' ne)
    cases d with
    | zero =>
      simp only [fits] at ha hb
      exact left (by rw [ha.1,hb.1]) ha.2 hb.2
    | succ d =>
      simp only [fits] at ha hb
      by_cases eq : add a b = add c e
      · exact left (same_deriv eq) ha.1 hb.1
      have small := ih ha.2 hb.2 eq
      have lower := Nat.le_trans small (Nat.mul_le_mul_left _ (add_dist_le a b c e))
      rw [Nat.pow_succ, Nat.pow_succ, dist, Nat.mul_right_comm (2^d) 2]
      exact Nat.mul_le_mul_right _ lower

#print axioms add_dist_le
#print axioms same_deriv
#print axioms same_zero
#print axioms minimum_dist
end Cube
end Audit207
