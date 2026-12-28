import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Algebra.Field.Rat

/-! Two ways of obtaining a nonzero reduction modulo a prime. -/
namespace WallFinite
open Finset

def away {p : ℕ} (hp : p.Prime) : Subring ℚ where
  carrier := {x | ¬ p ∣ x.den}
  zero_mem' := by simp [hp.ne_one]
  one_mem' := by simp [hp.ne_one]
  neg_mem' {x} h := by simpa only [Set.mem_ofPred_eq,Rat.neg_den] using h
  add_mem' {x y} hx hy := fun h => (hp.dvd_mul.mp (h.trans (Rat.add_den_dvd x y))).elim hx hy
  mul_mem' {x y} hx hy := fun h => (hp.dvd_mul.mp (h.trans (Rat.mul_den_dvd x y))).elim hx hy

theorem large_prime (S : Finset ℚ) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ (∀ x ∈ Subring.closure (S : Set ℚ), ¬ p ∣ x.den) := by
  obtain ⟨p,big,hp⟩ := Nat.exists_infinite_primes (max B (S.sup Rat.den) + 1)
  refine ⟨p,by omega,hp,?_⟩
  have h : Subring.closure (S : Set ℚ) ≤ away hp := by
    apply Subring.closure_le.mpr
    intro x hx hd
    have hxle := le_sup (f:=Rat.den) (show x ∈ S from hx)
    have := Nat.le_of_dvd x.den_pos hd
    omega
  exact fun x hx => h hx

variable {N : Type} [AddCommGroup N]

theorem rational_witness (f : N →+ ℚ) (x : N) (one : f x = 1)
    (S : Finset ℚ) (small : ∀ y, f y ∈ Subring.closure (S : Set ℚ)) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ ¬ ∃ y : N, p • y = x := by
  obtain ⟨p,big,hp,away⟩ := large_prime S B
  refine ⟨p,big,hp,?_⟩
  rintro ⟨y,e⟩
  have h : (p : ℚ) * f y = 1 := by rw [← nsmul_eq_mul,← map_nsmul,e,one]
  have eq := eq_inv_of_mul_eq_one_right h
  have bad := away (f y) (small y)
  rw [eq,Rat.inv_natCast_den_of_pos hp.pos] at bad
  exact bad dvd_rfl

theorem bounded_witness [Nontrivial N] (ann : ∃ d : ℕ, 0 < d ∧ ∀ x : N, d • x = 0) :
    ∃ p : ℕ, p.Prime ∧ ∃ x : N, ¬ ∃ y : N, p • y = x := by
  classical
  let d := Nat.find ann
  obtain ⟨pos,kill⟩ : 0 < d ∧ ∀ x : N, d • x = 0 := Nat.find_spec ann
  have ne : d ≠ 1 := by
    obtain ⟨x,hx⟩ := exists_ne (0 : N)
    exact fun he => hx (by simpa only [he,one_nsmul] using kill x)
  obtain ⟨p,prime,div⟩ := Nat.exists_prime_and_dvd ne
  obtain ⟨r,eq⟩ := div
  refine ⟨p,prime,?_⟩
  by_contra! all
  have rp : 0 < r := Nat.pos_of_ne_zero (fun h => by rw [eq,h,Nat.mul_zero] at pos;omega)
  have lt : r < d := by rw [eq]; simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right prime.one_lt rp
  apply Nat.find_min ann lt
  refine ⟨rp,fun x => ?_⟩
  obtain ⟨y,rfl⟩ := all x
  rw [← mul_nsmul,← eq,kill]

#print axioms away
#print axioms large_prime
#print axioms rational_witness
#print axioms bounded_witness
end WallFinite
