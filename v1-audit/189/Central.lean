import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Commutator.Basic

namespace SixCopies

variable {I K N : Type} [Fintype I] [CommGroup K] [Group N] (j : K →* N)

/-- Elements with entries in the common central subgroup and total product one. -/
def collapse (I : Type) [Fintype I] : Subgroup (I → N) where
  carrier := {x | ∃ k : I → K, (∏ i, k i) = 1 ∧ ∀ i, j (k i) = x i}
  one_mem' := ⟨fun _ => 1, by simp, fun i => by simp⟩
  mul_mem' := by
    rintro a b ⟨u, hu, ha⟩ ⟨v, hv, hb⟩
    exact ⟨fun i => u i * v i, by rw [Finset.prod_mul_distrib, hu, hv, one_mul],
      fun i => by simp only [map_mul, ha, hb, Pi.mul_apply]⟩
  inv_mem' := by
    rintro a ⟨u, hu, ha⟩
    exact ⟨fun i => (u i)⁻¹, by rw [Finset.prod_inv_distrib, hu, inv_one],
      fun i => by simp only [map_inv, ha, Pi.inv_apply]⟩

theorem central (hc : ∀ k n, Commute (j k) n) (x : I → N) (hx : x ∈ collapse j I)
    (y : I → N) : x * y = y * x := by
  obtain ⟨u, _, h⟩ := hx
  funext i
  simp only [Pi.mul_apply, ← h i]
  exact (hc _ _).eq

theorem invariant (σ : Equiv.Perm I) (x : I → N) (hx : x ∈ collapse j I) :
    (fun i => x (σ i)) ∈ collapse j I := by
  obtain ⟨u, hu, h⟩ := hx
  exact ⟨fun i => u (σ i), (Equiv.prod_comp σ u).trans hu, fun i => h (σ i)⟩

variable [DecidableEq I]

def single {G : Type} [Group G] (i : I) (x : G) : I → G := fun t => if t = i then x else 1

theorem survives (hj : Function.Injective j) (i : I) (x : N)
    (hx : single i x ∈ collapse j I) : x = 1 := by
  obtain ⟨u, hu, h⟩ := hx
  have eq : u = single i (u i) := by
    funext t
    by_cases e : t = i
    · simp [single, e]
    apply hj
    rw [h]
    simp [single, e]
  have z := congrArg (fun f : I → K => ∏ t, f t) eq
  simp [single, hu] at z
  have at_i := h i
  simpa [single, ← z] using at_i.symm

theorem identify (i l : I) (k : K) :
    single i (j k) * (single l (j k))⁻¹ ∈ collapse j I := by
  refine ⟨fun t => single i k t * (single l k t)⁻¹, ?_, ?_⟩
  · rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    simp [single]
  · intro t
    simp only [Pi.mul_apply, Pi.inv_apply, map_mul, map_inv, single]
    split_ifs <;> simp

end SixCopies

namespace LiftObstruction

variable {L A : Type} [Group L] [AddCommGroup A]
variable (a c : L → A) (b : L → ℤ)
    (mul : ∀ x y, c (x*y) = c x + c y + b y • a x)
include mul

theorem determinant (x y : L) (h : Commute x y) : b y • a x = b x • a y := by
  have eq := (mul x y).symm.trans ((congrArg c h.eq).trans (mul y x))
  rw [add_comm (c y) (c x)] at eq
  exact add_left_cancel eq

theorem cannot_lift (x y : L) (hx : a x ≠ 0) (hy : b y = 1)
    (hz : a y = 0) : ¬Commute x y := by
  intro h
  exact hx (by simpa [hy, hz] using determinant a c b mul x y h)

theorem no_section {P : Type} [Group P] (u v : P) (h : Commute u v) :
    ¬∃ s : P →* L, a (s u) ≠ 0 ∧ b (s v) = 1 ∧ a (s v) = 0 := by
  rintro ⟨s, ha, hb, hz⟩
  exact cannot_lift a c b mul _ _ ha hb hz (by change s u * s v = s v * s u; rw [← map_mul, ← map_mul, h.eq])
end LiftObstruction

namespace ExactKernel
open Subgroup
open scoped commutatorElement
variable {F L H E : Type} [Group F] [Group L] [Group H] [Group E]

theorem central_inclusion (D : Subgroup F) (v : F →* L)
    (hc : ∀ x ∈ D, ∀ y, Commute (v x) (v y)) :
    ⁅(⊤ : Subgroup F), D⁆ ≤ v.ker := by
  apply commutator_le.mpr
  intro y _ x hx
  rw [MonoidHom.mem_ker, map_commutatorElement]
  exact commutatorElement_eq_one_iff_mul_comm.mpr (hc x hx y).symm.eq

theorem kernel (D : Subgroup F) (v : F →* L) (q : F →* H) (φ : L →* E) (i : H →* E)
    (hc : ∀ x ∈ D, ∀ y, Commute (v x) (v y))
    (hq : q.ker = ⁅(⊤ : Subgroup F), D⁆)
    (hi : Function.Injective i) (he : ∀ x, φ (v x) = i (q x)) :
    v.ker = ⁅(⊤ : Subgroup F), D⁆ := by
  refine le_antisymm ?_ (central_inclusion D v hc)
  rw [← hq]
  intro x hx
  rw [MonoidHom.mem_ker] at hx ⊢
  apply hi
  rw [← he, hx, map_one, map_one]
end ExactKernel

theorem no_subgroup {L H P E : Type} [Group L] [Group H] [Group P] [Group E]
    (π : L →* P) (f : L →* E) (ρ : E →* P)
    (hc : ∀ x, π x = 1 → ∀ y, Commute x y)
    (hf : ∀ x, ρ (f x) = π x)
    (he : ∀ x, x * x = 1 → ρ x = 1)
    (g h : H) (hs : g * g = 1) (hn : ¬Commute g h) :
    ¬∃ i : H →* L, Function.Injective i := by
  rintro ⟨i, hi⟩
  have z : π (i g) = 1 := by
    rw [← hf]
    apply he
    rw [← map_mul, ← map_mul, hs, map_one, map_one]
  apply hn
  change g * h = h * g
  apply hi
  rw [map_mul, map_mul, (hc (i g) z (i h)).eq]

#print axioms SixCopies.central
#print axioms SixCopies.invariant
#print axioms SixCopies.survives
#print axioms SixCopies.identify
#print axioms LiftObstruction.determinant
#print axioms LiftObstruction.cannot_lift
#print axioms LiftObstruction.no_section
#print axioms no_subgroup
#print axioms ExactKernel.central_inclusion
#print axioms ExactKernel.kernel
