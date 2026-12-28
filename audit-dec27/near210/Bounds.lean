import Rounding
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Scalar steps for the endpoint calculation. The cube expansion and the
construction of polynomial phases from the corrected tensors are separate. -/
namespace Round210

theorem normalize {r x : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (lo : -1 ≤ x) (hi : x ≤ 1) :
    1-r ≤ 1-r*x ∧ 1-x ≤ 2*(1-r*x) := by
  have u := mul_nonneg hr (sub_nonneg.mpr hi)
  have v := mul_nonneg (sub_nonneg.mpr hr') (show 0 ≤ 1+x by linarith)
  constructor <;> linarith

theorem jensen {G : Type} [Fintype G] [AddCommGroup G] (f : G → ℝ) :
    (av f)^2 ≤ av (fun x => (f x)^2) := by
  have pull (s : ℝ) : av (fun x => s*f x) = s*av f := by
    simp only [av, ← Finset.mul_sum]
    ring
  have h := mono (f := fun x => 2 * av f * f x)
    (g := fun x => (f x)^2 + (av f)^2) fun x => by nlinarith [sq_nonneg (f x - av f)]
  rw [pull,plus,constant] at h
  linarith

theorem square_uniform {G : Type} [AddCommGroup G] [Fintype G]
    (f : G → G → G → ℝ) (nn : ∀ x y z, 0 ≤ f x y z)
    (a : ∀ u v y z, f (u+v) y z ≤ f u y z + f v y z)
    (b : ∀ x u v z, f x (u+v) z ≤ f x u z + f x v z)
    (c : ∀ x y u v, f x y (u+v) ≤ f x y u + f x y v)
    {E : ℝ} (h : av (fun x => av (fun y => av (fun z => (f x y z)^2))) ≤ 4*E)
    (x y z : G) : (f x y z)^2 ≤ 16^2*E := by
  have j := jensen (fun i => av (fun k => av (f i k)))
  have q := j.trans (mono fun i => (jensen (fun k => av (f i k))).trans
    (mono fun k => jensen (f i k)))
  have s := pow_le_pow_left₀ (nn x y z) (uniform f a b c x y z) 2
  rw [mul_pow] at s
  linarith

theorem power_gap {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) (n : ℕ) :
    1 - t^n ≤ n*(1-t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have u := mul_le_mul_of_nonneg_right (pow_le_one₀ lo hi (n := n)) (sub_nonneg.mpr hi)
    rw [pow_succ,Nat.cast_succ]
    linarith

theorem thresholds {t δ E : ℝ} (lo : 0 < δ) (h : δ ≤ t) (hi : t ≤ 1)
    (e : E = 1 - t^16) (near : 1-δ ≤ (1:ℝ)/2^36) :
    E ≤ 16*(1-δ) ∧ 576^2*E < (1/100:ℝ)^2 := by
  have gap := power_gap (lo.le.trans h) hi 16
  norm_num at gap
  constructor <;> linarith

theorem finish {E δ r s u v α : ℝ} (gap : E ≤ 16*(1-δ))
    (start : r^2 ≤ 16^2*E) (third : s^2 ≤ (6*r)^2) (second : u^2 ≤ (6*s)^2)
    (first : v^2 ≤ (6*u)^2) (endpt : 1-α ≤ v^2/2+E) :
    1-95551504*(1-δ) ≤ α := by
  linarith

theorem slope {t α : ℝ} (lo : 1/2 ≤ α) (le : α ≤ t) (hi : t ≤ 1)
    (rough : 1-95551504*(1-t) ≤ α)
    (expand : t^16 - α^16 ≤ 3^16 * (1-α^2)^2) :
    t-α ≤ (2^15 * 3^16 * (2*95551504)^2)*(1-t)^2 := by
  have ap : 0 ≤ α := by linarith
  have tp := ap.trans le
  have s : (1:ℝ)/2^15 ≤ α^15 := by
    simpa only [div_pow,one_pow] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) lo 15
  have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ap le 15) tp
  have c := mul_le_mul_of_nonneg_left s (sub_nonneg.mpr le)
  have e : 1-α^2 ≤ 2*95551504*(1-t) := by nlinarith [sq_nonneg (1-α)]
  have r := pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ ap (le.trans hi))) e 2
  rw [mul_pow] at r
  rw [show t^16=t*t^15 by ring, show α^16=α*α^15 by ring] at expand
  linarith

#print axioms normalize
#print axioms jensen
#print axioms square_uniform
#print axioms power_gap
#print axioms thresholds
#print axioms finish
#print axioms slope
end Round210
