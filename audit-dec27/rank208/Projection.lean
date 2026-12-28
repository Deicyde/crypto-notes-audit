import Scalar
import Clifford

/-! Realize the ten operator conditions inside the polynomial matrices of the
original statement. -/
namespace Rank208
noncomputable section
open FourierGrowth Clifford
variable {K : Type} [Field K] [NeZero (2:K)] {r : ℕ}
abbrev Mat (K : Type) (r : ℕ) := Matrix (Fin r) (Fin r) K
abbrev Poly (K : Type) [Field K] (r : ℕ) := Mat (MvPolynomial (Fin 5) K) r

def Good (P : Poly K r) : Prop :=
    (∀ i j, (P i j).totalDegree ≤ 3) ∧
    (∀ x, valueAt P x * valueAt P x = valueAt P x) ∧ pinned (valueAt P)

section Ring
variable {R : Type} [Ring R] {a b c d : R}

theorem plus {x : R} (h : x^2 = 1) : (1+x)*(1+x) = (1+x)+(1+x) := by
  rw [pow_two] at h
  rw [add_mul, mul_add x, h, one_mul, mul_one]
  abel

theorem minus {x : R} (h : x^2 = 1) : (1-x)*(1-x) = (1-x)+(1-x) := by
  rw [sub_eq_add_neg]
  exact plus (by rw [neg_sq,h])

theorem idempotent_twice (h : Intervals a b c d) (k : ℕ) (hk : k < 32) :
    let u := twice 1 a b c d k
    u*u = u+u := by
  dsimp only
  interval_cases k <;>
    first | exact plus h.hbc | exact plus h.hcd | exact plus h.hab | exact minus h.habcd
          | exact minus h.habc | exact plus h.ha | exact minus h.hbcd | exact plus h.hd
          | exact plus h.hb | exact plus h.hc | exact plus (show (1:R)^2 = 1 by simp)
          | exact (show (0:R)*0=0+0 by simp)
end Ring

def photo (a b c d : Mat K r) (x : Bits 5) : Mat K r :=
  (2:K)⁻¹ • twice 1 a b c d (mask 5 x)

theorem photo_pin (a b c d : Mat K r) : pinned (photo a b c d) := by
  intro k hk h
  have he : twice (1 : Mat K r) a b c d k = if high k then (1:Mat K r)+1 else 0 := by
    interval_cases k <;> first | rfl | contradiction
  rw [photo, mask_point hk, he]
  split
  · rw [← two_smul K,inv_smul_smul₀ (NeZero.ne (2:K))]
  · exact smul_zero _

theorem photo_idem {a b c d : Mat K r} (h : Intervals a b c d) (x : Bits 5) :
    photo a b c d x * photo a b c d x = photo a b c d x := by
  unfold photo
  rw [smul_mul_assoc, mul_smul_comm, idempotent_twice h _ (mask_lt 5 x),
    ← two_smul K, inv_smul_smul₀ (NeZero.ne (2:K))]

omit [NeZero (2:K)] in
theorem photo_degree (a b c d : Mat K r) (i j : Fin r) :
    HasCubeDegreeLE (fun x => photo a b c d x i j) 3 := by
  let g : Mat K r →+ K := {
    toFun := fun M => (2:K)⁻¹ * M i j
    map_zero' := by simp
    map_add' := by intros; simp [mul_add] }
  exact (degree_iff (n:=5) (d:=3) (fun k => g (twice 1 a b c d k))).mpr
    (map_test g _ (passes 1 a b c d))

theorem realize {a b c d : Mat K r} (h : Intervals a b c d) :
    ∃ P : Poly K r, Good P ∧ valueAt P = photo a b c d := by
  choose p deg ev using fun i j => photo_degree a b c d i j
  have eq : valueAt (Matrix.of p) = photo a b c d := by
    funext x
    ext i j
    exact (ev i j x).symm
  exact ⟨Matrix.of p,⟨deg,by rw [eq]; exact photo_idem h,by rw [eq]; exact photo_pin a b c d⟩,eq⟩

#print axioms plus
#print axioms minus
#print axioms idempotent_twice
#print axioms photo_pin
#print axioms photo_idem
#print axioms photo_degree
#print axioms realize
end
end Rank208
