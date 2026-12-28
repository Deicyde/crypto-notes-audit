import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Dynamics.PeriodicPts.Lemmas

/- A degree bound for the two order-three permutations in the presentation.
It does not require a classification of their generated subgroup. -/
namespace WallAudit.Small
open Equiv Function
variable {I : Type*} [Fintype I] {u v z : Perm I}

theorem six [DecidableEq I] (z2 : z^2 = 1) (u3 : u^3 = 1)
    (cu : _root_.Commute z u) {x : I} (zx : z x ≠ x) (ux : u x ≠ x) :
    6 ≤ z.support.card := by
  have hz : minimalPeriod z x = 2 := by
    refine minimalPeriod_eq_prime_iff.mpr ⟨?_, zx⟩
    change (⇑z)^[2] x = x
    rw [← Perm.coe_pow, z2]
    rfl
  have hu : minimalPeriod u x = 3 := by
    refine minimalPeriod_eq_prime_iff.mpr ⟨?_, ux⟩
    change (⇑u)^[3] x = x
    rw [← Perm.coe_pow, u3]
    rfl
  have c : Function.Commute z u := fun i => DFunLike.congr_fun cu.eq i
  have h : minimalPeriod (z ∘ u) x = 6 := by
    rw [c.minimalPeriod_of_comp_eq_mul_of_coprime, hz, hu]
    rw [hz, hu]
    decide
  have stay : ∀ n : ℕ, (z ∘ u)^[n] x ∈ z.support := by
    intro n
    apply Perm.mem_support.mpr
    have e : Function.Commute z (z ∘ u) := (Function.Commute.refl z).comp_right c
    rw [e.iterate_right n x]
    exact ((z.injective.comp u.injective).iterate n).ne zx
  let f : Fin 6 → z.support := fun i => ⟨_, stay i.val⟩
  have inj : Injective f := by
    intro i j e
    apply Fin.ext
    have in_range (k : Fin 6) : k.val ∈ Set.Iio (minimalPeriod (z ∘ u) x) := by
      rw [h]
      exact k.isLt
    exact iterate_injOn_Iio_minimalPeriod (in_range i) (in_range j) (congrArg Subtype.val e)
  simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective f inj

theorem even_of_cube [DecidableEq I] (u3 : u^3 = 1) : Perm.sign u = 1 := by
  rw [Perm.sign_of_cycleType_eq_replicate (by decide : 0 < 3)
    (Perm.cycleType_of_pow_prime_eq_one u3), ite_eq_left (show Odd 3 from ⟨1,rfl⟩)]

theorem eight (u3 : u^3 = 1) (v3 : v^3 = 1) (hz : z = (u*v)^3) (nz : z ≠ 1)
    (cu : _root_.Commute z u) (cv : _root_.Commute z v) (z2 : z^2 = 1) :
    8 ≤ Fintype.card I := by
  classical
  obtain ⟨x,zx⟩ : ∃ x : I, z x ≠ x := by
    by_contra! h
    exact nz (Perm.ext h)
  have low : 6 ≤ z.support.card := by
    by_cases hu : u x = x
    · apply six z2 v3 cv zx
      intro hv
      apply zx
      rw [hz]
      simp only [pow_succ, pow_zero, Perm.mul_apply, hu, hv, Perm.one_apply]
    · exact six z2 u3 cu zx hu
  have high := z.support.card_le_univ
  have even : Perm.sign z = 1 := by
    rw [hz, map_pow, map_mul, even_of_cube u3, even_of_cube v3, one_mul, one_pow]
  rw [Perm.sign_of_pow_two_eq_one z2, Perm.card_fixedPoints, Perm.sum_cycleType] at even
  by_contra! lt
  have count : (Fintype.card I - (Fintype.card I - z.support.card)) / 2 = 3 := by omega
  rw [count] at even
  exact (by decide : (-1 : ℤˣ)^3 ≠ 1) even

#print axioms six
#print axioms even_of_cube
#print axioms eight
end WallAudit.Small
