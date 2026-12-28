import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Correction in turns. The target can be any additive group equipped with
a map from the reals that kills no nonzero number strictly between -1 and 1. -/
namespace Round210
open Finset
variable {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H]

noncomputable def av (f : G → ℝ) : ℝ := (Fintype.card G : ℝ)⁻¹ * ∑ x, f x

theorem constant (r : ℝ) : av (fun _ : G => r) = r := by
  have pos : (0:ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  simp only [av, sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ pos.ne', one_mul]

omit [AddCommGroup G] in
theorem plus (f g : G → ℝ) : av (fun x => f x + g x) = av f + av g := by
  simp only [av,sum_add_distrib,mul_add]

theorem shift (f : G → ℝ) (a : G) : av (fun x => f (a+x)) = av f := by
  unfold av
  exact congrArg _ (Fintype.sum_equiv (Equiv.addLeft a) _ _ fun _ => rfl)

theorem mono {f g : G → ℝ} (h : ∀ x, f x ≤ g x) : av f ≤ av g := by
  have pos : (0:ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h i) (inv_pos.mpr pos).le

theorem interval {f : G → ℝ} {B : ℝ} (h : ∀ x, -B ≤ f x ∧ f x ≤ B) :
    -B ≤ av f ∧ av f ≤ B := by
  exact ⟨(constant (G := G) (-B)).symm.le.trans (mono fun i => (h i).1),
    (mono fun i => (h i).2).trans (constant (G := G) B).le⟩

theorem split (f : G → ℝ) (sub : ∀ a b, f (a+b) ≤ f a + f b) (x : G) :
    f x ≤ 2 * av f := by
  have eq : av (fun u => f (x-u)) = av f := by
    unfold av
    exact congrArg _ (Fintype.sum_equiv (Equiv.subLeft x) _ _ fun _ => rfl)
  have h := mono (f := fun _ : G => f x) (g := fun u => f (x-u) + f u)
    fun u => by simpa only [sub_add_cancel] using sub (x-u) u
  rw [constant, plus, eq] at h
  linarith

theorem uniform (f : G → G → G → ℝ)
    (a : ∀ u v y z, f (u+v) y z ≤ f u y z + f v y z)
    (b : ∀ x u v z, f x (u+v) z ≤ f x u z + f x v z)
    (c : ∀ x y u v, f x y (u+v) ≤ f x y u + f x y v)
    (x y z : G) :
    f x y z ≤ 8 * av (fun u => av (fun v => av (f u v))) := by
  have double (g : G → ℝ) : av (fun i => 2 * g i) = 2 * av g := by
    simp only [two_mul,plus]
  have yz (u : G) : f u y z ≤ 4 * av (fun v => av (f u v)) := by
    have h := split (fun v => f u v z) (fun i j => b u i j z) y
    have m := mono fun v => split (f u v) (c u v) z
    rw [double] at m
    linarith
  have h := split (fun u => f u y z) (fun i j => a i j y z) x
  have m := mono yz
  have four (g : G → ℝ) : av (fun i => 4 * g i) = 4 * av g := by
    have p := double fun i => 2 * g i
    rw [double g] at p
    simpa only [← mul_assoc,show (2:ℝ)*2=4 by norm_num] using p
  rw [four] at m
  linarith

def ShortKernel (π : ℝ →+ H) := ∀ x : ℝ, -1 < x → x < 1 → π x = 0 → x = 0

omit [Fintype G] in
theorem cocycle (π : ℝ →+ H) (faith : ShortKernel π)
    (f : G → H) (d : G → G → ℝ)
    (lift : ∀ x y, π (d x y) = f x + f y - f (x+y))
    {B : ℝ} (tiny : 4*B < 1) (small : ∀ x y, -B ≤ d x y ∧ d x y ≤ B)
    (x y z : G) : d x y + d (x+y) z = d y z + d x (y+z) := by
  obtain ⟨h1,h2⟩ := small x y
  obtain ⟨h3,h4⟩ := small (x+y) z
  obtain ⟨h5,h6⟩ := small y z
  obtain ⟨h7,h8⟩ := small x (y+z)
  apply sub_eq_zero.mp
  apply faith _ (by linarith) (by linarith)
  simp only [map_sub,map_add,lift,add_assoc x y z]
  abel

theorem average (d : G → G → ℝ)
    (h : ∀ x y z, d x y + d (x+y) z = d y z + d x (y+z)) (x y : G) :
    d x y = av (d x) + av (d y) - av (d (x+y)) := by
  have eq := congrArg av (funext (h x y))
  change av (fun z => d x y + d (x+y) z) = av (fun z => d y z + d x (y+z)) at eq
  rw [plus,plus,constant,shift] at eq
  linarith

theorem correct (π : ℝ →+ H) (faith : ShortKernel π)
    (f : G → H) (d : G → G → ℝ)
    (lift : ∀ x y, π (d x y) = f x + f y - f (x+y))
    {B : ℝ} (tiny : 4*B < 1) (small : ∀ x y, -B ≤ d x y ∧ d x y ≤ B) :
    ∃ β : G → ℝ, (∀ x, -B ≤ β x ∧ β x ≤ B) ∧
      ∀ x y, f (x+y) - π (β (x+y)) = (f x - π (β x)) + (f y - π (β y)) := by
  refine ⟨fun x => av (d x),fun x => interval (small x),fun x y => ?_⟩
  have eq := lift x y
  rw [average d (cocycle π faith f d lift tiny small) x y,map_sub,map_add] at eq
  have e : f (x+y) = (f x + f y) - π (av (d x)) - π (av (d y)) + π (av (d (x+y))) := by
    rw [← sub_eq_zero]
    calc
      _ = (π (av (d x)) + π (av (d y)) - π (av (d (x+y)))) - (f x + f y - f (x+y)) := by abel
      _ = 0 := sub_eq_zero.mpr eq
  rw [e]
  abel

theorem rigid (π : ℝ →+ H) (faith : ShortKernel π)
    (f : G → H) (add : ∀ x y, f (x+y) = f x + f y)
    (v : G → ℝ) (lift : ∀ x, π (v x) = f x)
    {B : ℝ} (tiny : 3*B < 1) (small : ∀ x, -B ≤ v x ∧ v x ≤ B)
    (x : G) : f x = 0 := by
  have h (y : G) : v (x+y) = v x + v y := by
    obtain ⟨a,b⟩ := small x
    obtain ⟨c,d⟩ := small y
    obtain ⟨e,g⟩ := small (x+y)
    apply sub_eq_zero.mp
    apply faith _ (by linarith) (by linarith)
    rw [map_sub,map_add,lift,lift,lift,add,sub_self]
  have e := shift v x
  simp only [h,plus,constant] at e
  rw [←lift x,show v x = 0 by linarith,map_zero]

#print axioms split
#print axioms uniform
#print axioms cocycle
#print axioms average
#print axioms correct
#print axioms rigid
end Round210
