import Slots
import Mathlib.Topology.Instances.AddCircle.Real

namespace Round210

noncomputable def circle : ℝ →+ UnitAddCircle :=
  QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))

theorem circle_kernel : ShortKernel circle := by
  intro x lo hi eq
  change (x : UnitAddCircle) = 0 at eq
  obtain ⟨m,hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp eq
  rw [zsmul_eq_mul,mul_one] at hm
  have l : (-1:ℤ) < m := by exact_mod_cast (show (-1:ℝ) < m by linarith)
  have u : m < (1:ℤ) := by exact_mod_cast (show (m:ℝ) < 1 by linarith)
  rw [show m = 0 by omega, Int.cast_zero] at hm
  exact hm.symm

variable {G : Type} [AddCommGroup G] [Fintype G] {B : ℝ}

theorem bilinear (tiny : 12*B < 1) (t : G → G → UnitAddCircle)
    (first : ∀ x y z, Close circle B (t x z + t y z) (t (x+y) z))
    (xy : ∀ x y, t x y = t y x) :
    ∃ u : G → G → UnitAddCircle,
      (∀ y, Linear (fun x => u x y)) ∧ (∀ x, Linear (u x)) ∧
      (∀ x y, u x y = u y x) ∧ ∀ x y, Close circle B (t x y) (u x y) := by
  have ex (y) := repair circle_kernel (f := fun x => t x y) (B := B) (by linarith)
    (fun i j => first i j y)
  let u := fun x y => Classical.choose (ex y) x
  have l₁ (y) : Linear (fun x => u x y) := (Classical.choose_spec (ex y)).1
  have near (x y) : Close circle B (t x y) (u x y) := (Classical.choose_spec (ex y)).2 x
  have l₂ (x) : Linear (u x) := by
    intro i j
    exact other circle_kernel tiny (l₁ i) (l₁ j) (l₁ (i+j))
      (fun a => near a i) (fun a => near a j) (fun a => near a (i+j))
      (fun a => by rw [xy a i,xy a j,xy a (i+j)];exact first i j a) x
  refine ⟨u,l₁,l₂,?_,near⟩
  intro x y
  have e := unique circle_kernel (l₁ y) (l₂ y) (B := B+B) (by linarith)
    (fun a => (near a y).symm.trans (by rw [xy a y];exact near y a))
  exact congrFun e x

omit [Fintype G] in
theorem two_torsion (two : ∀ x : G, x+x = 0) {u : G → UnitAddCircle} (lin : Linear u)
    (x : G) : u x + u x = 0 := by
  have z := lin 0 0
  rw [zero_add] at z
  have h : u 0 = 0 := add_left_cancel (show u 0 + u 0 = u 0 + 0 by rw [← z,add_zero])
  rw [← lin x x,two,h]

theorem balanced (two : ∀ x : G, x+x = 0) (tiny : 12*B < 1) (t : G → G → G → UnitAddCircle)
    (first : ∀ x y z w, Close circle B (t x z w + t y z w) (t (x+y) z w))
    (xy : ∀ x y z, t x y z = t y x z) (yz : ∀ x y z, t x y z = t x z y)
    (same : ∀ x y, t x x y = t x y y) :
    ∃ u, Tri u ∧ (∀ x y, u x x y = u x y y) ∧ ∀ x y z, Close circle B (t x y z) (u x y z) := by
  obtain ⟨u,lin,near⟩ := trilinear circle_kernel tiny t first xy yz
  refine ⟨u,lin,?_,near⟩
  intro x y
  have close := (near x x y).symm.trans (C := B) (w := u x y y)
    (by rw [same];exact near x y y)
  obtain ⟨r,⟨l,h⟩,e⟩ := close
  have left : u x x y + u x x y = 0 := two_torsion two (lin.1 x y) x
  have right : u x y y + u x y y = 0 := two_torsion two (lin.1 y y) x
  have z : circle (r+r) = 0 := by
    rw [map_add,e]
    calc
      _ = (u x x y + u x x y) - (u x y y + u x y y) := by abel
      _ = 0 := by rw [left,right,sub_self]
  have value := circle_kernel _ (by linarith) (by linarith) z
  rw [show r = 0 by linarith, map_zero] at e
  exact sub_eq_zero.mp e.symm

#print axioms circle_kernel
#print axioms bilinear
#print axioms two_torsion
#print axioms balanced
end Round210
