import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Reconstruction from edge parity. Work entirely with integer sums
and twice the coset minimum to avoid Fourier normalization conventions. -/

namespace Edge180
open Finset
variable {X I J : Type} [AddCommGroup X] [Fintype X] [Fintype I] [Fintype J]

structure Sign (X : Type) [AddCommGroup X] where
  val : X → ℤ
  unit : ∀ x, val x = 1 ∨ val x = -1
  add : ∀ x y, val (x+y) = val x * val y

def Sign.active (u : Sign X) := ∃ x, u.val x = -1

def inner (u v : Sign X) := ∑ x, u.val x * v.val x

theorem cancel {f : X → ℤ} {y : X} (h : ∀ x, f (y+x) = -f x) : ∑ x, f x = 0 := by
  have eq := Equiv.sum_comp (Equiv.addLeft y) f
  change (∑ x, f (y+x)) = ∑ x, f x at eq
  simp only [h, sum_neg_distrib] at eq
  omega

theorem vanishes {u : Sign X} (ha : u.active) : ∑ x, u.val x = 0 := by
  obtain ⟨y,h⟩ := ha
  exact cancel (y := y) fun x => by rw [u.add,h,neg_one_mul]

theorem cross {u v : Sign X} (ne : u.val ≠ v.val) : inner u v = 0 := by
  obtain ⟨y,diff⟩ := Function.ne_iff.mp ne
  have minus : u.val y * v.val y = -1 := by
    rcases u.unit y with h|h <;> rcases v.unit y with k|k <;> simp_all
  apply cancel (y := y)
  intro x
  rw [u.add, v.add, mul_mul_mul_comm, minus, neg_one_mul]

theorem diagonal (u : Sign X) : inner u u = Fintype.card X := by
  have one (x : X) : u.val x * u.val x = 1 := by
    rcases u.unit x with h|h <;> simp [h]
  simp [inner,one]

def table (u : I → Sign X) (w : I → ℤ) (x : X) := ∑ i, w i * (1 - (u i).val x)
def coeff (f : X → ℤ) (v : Sign X) := ∑ x, f x * v.val x

theorem expand (u : I → Sign X) (w : I → ℤ) {v : Sign X} (ha : v.active) :
    coeff (table u w) v = ∑ i, -(w i * inner (u i) v) := by
  simp only [coeff, table, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [mul_assoc, sub_mul, one_mul, ← mul_sum, sum_sub_distrib, vanishes ha,
    zero_sub, mul_neg, inner]

theorem absent (u : I → Sign X) (w : I → ℤ) {v : Sign X} (ha : v.active)
    (ne : ∀ i, (u i).val ≠ v.val) : coeff (table u w) v = 0 := by
  rw [expand u w ha]
  exact sum_eq_zero fun i _ => by rw [cross (ne i),mul_zero,neg_zero]

theorem detects (u : I → Sign X) (w : I → ℤ) (sep : Function.Injective fun i => (u i).val)
    (i : I) (ha : (u i).active) :
    coeff (table u w) (u i) = -(w i * Fintype.card X) := by
  rw [expand u w ha, sum_eq_single_of_mem i (mem_univ i), diagonal]
  exact fun j _ ne => by rw [cross (show (u j).val ≠ (u i).val from fun h => ne (sep h)), mul_zero, neg_zero]

theorem find_sign {u : I → Sign X} {v : J → Sign X} {w : I → ℤ} {z : J → ℤ}
    (hu : ∀ i, (u i).active) (su : Function.Injective fun i => (u i).val)
    (pw : ∀ i, 0 < w i) (same : table u w = table v z) (i : I) :
    ∃ j, (v j).val = (u i).val := by
  by_contra! ne
  have h := detects u w su i (hu i)
  rw [same, absent v z (hu i) ne] at h
  have hp : 0 < (Fintype.card X : ℤ) := by exact_mod_cast Fintype.card_pos
  exact (mul_pos (pw i) hp).ne' (by omega)

theorem recover {u : I → Sign X} {v : J → Sign X} {w : I → ℤ} {z : J → ℤ}
    (hu : ∀ i, (u i).active) (hv : ∀ j, (v j).active)
    (su : Function.Injective fun i => (u i).val) (sv : Function.Injective fun j => (v j).val)
    (pw : ∀ i, 0 < w i) (pz : ∀ j, 0 < z j) (same : table u w = table v z) :
    ∃ e : I ≃ J, ∀ i, (v (e i)).val = (u i).val ∧ z (e i) = w i := by
  let p (i : I) := Classical.choose (find_sign hu su pw same i)
  have pe (i : I) : (v (p i)).val = (u i).val := Classical.choose_spec (find_sign hu su pw same i)
  have bij : Function.Bijective p := by
    constructor
    · intro i j hij
      apply su
      change (u i).val = (u j).val
      rw [← pe, ← pe, hij]
    · intro j
      obtain ⟨i,hi⟩ := find_sign hv sv pz same.symm j
      exact ⟨i,sv ((pe i).trans hi)⟩
  refine ⟨Equiv.ofBijective p bij, fun i => ⟨pe i,?_⟩⟩
  change z (p i) = w i
  have val : coeff (table v z) (v (p i)) = coeff (table u w) (u i) := by
    rw [same]
    simp only [coeff,pe]
  rw [detects v z sv _ (hv _), detects u w su _ (hu _), neg_inj] at val
  have hp : 0 < (Fintype.card X : ℤ) := by exact_mod_cast Fintype.card_pos
  exact mul_right_cancel₀ hp.ne' val

#print axioms cancel
#print axioms vanishes
#print axioms cross
#print axioms diagonal
#print axioms expand
#print axioms absent
#print axioms detects
#print axioms find_sign
#print axioms recover

end Edge180
