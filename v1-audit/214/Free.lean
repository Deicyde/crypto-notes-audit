import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Prime
import Mathlib.Algebra.Module.Pi

/-!
A direct cancellation check with a fixed surviving multiplier. No minimality choice
and no assumption that all nonzero differential operators act injectively.
-/

namespace Freeness

variable {R M ι : Type} [CommRing R] [AddCommGroup M] [Module R M]
  {C : (ι → R) →ₗ[R] M} {g : M} {p z : R}

def Safe (C : (ι → R) →ₗ[R] M) (g : M) (p : R) : Prop :=
  Prime p ∧ Function.Injective (fun x : M => p • x) ∧
    ∃ q : R, ¬ p ∣ q ∧ ∃ b, C b = q • g

/-- Remove a bad factor while retaining an arbitrary remaining product z. -/
theorem strip (ind : Function.Injective C) (h : Safe C g p)
    (ha : ∃ a, C a = (p * z) • g) : ∃ c, C c = z • g := by
  obtain ⟨hp, reg, q, hq, b, hb⟩ := h
  obtain ⟨a, ha⟩ := ha
  have cross : q • a = p • z • b := by
    apply ind
    rw [map_smul, map_smul, map_smul, ha, hb, ← mul_smul, ← mul_smul, ← mul_smul, mul_comm q, mul_assoc]
  have div (i : ι) : p ∣ a i := by
    apply (hp.dvd_or_dvd (a := q) (b := a i) ?_).resolve_left hq
    exact ⟨(z • b) i, congrFun cross i⟩
  choose c hc using div
  have eq : a = p • c := funext hc
  refine ⟨c, reg ?_⟩
  exact (C.map_smul p c).symm.trans (by rw [← eq, ha, mul_smul])

/-- Repeated factors use the same safe witness each time. -/
theorem strip_all (ind : Function.Injective C) (ps : List R)
    (safe : ∀ p ∈ ps, Safe C g p) (a : ∃ a, C a = (ps.prod * z) • g) :
    ∃ c, C c = z • g := by
  induction ps with
  | nil => simpa using a
  | cons p ps ih =>
    apply ih (fun r hr => safe r (List.mem_cons_of_mem _ hr))
    apply strip ind (safe p List.mem_cons_self)
    simpa [mul_assoc] using a

section Detection

open Finset

variable {I : Type} [Fintype I] {n : ℕ}

/-- If differentiating x^b by β gives the same powers as differentiating
the pure n-th power at i by α, the smallest i-order forces equality. -/
theorem unique_hit (i : I) (a b α β : I → ℕ)
    (at_i : a i = n) (total : ∑ j, b j = n) (zero : ∀ j, j ≠ i → a j = 0)
    (min_i : α i ≤ β i) (same : ∀ j, b j + α j = a j + β j) :
    b = a ∧ β = α := by
  classical
  have hi := same i
  have ub : b i ≤ n := by
    rw [← total]
    exact single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have eqi : b i = n := by omega
  have eq : b = a := by
    funext j
    by_cases h : j = i
    · subst j
      exact eqi.trans at_i.symm
    rw [zero j h]
    have pair : b i + b j ≤ n := by
      rw [← total, ← sum_pair (Ne.symm h)]
      exact sum_le_sum_of_subset (subset_univ _)
    omega
  refine ⟨eq, ?_⟩
  funext j
  have := same j
  rw [eq] at this
  omega

/-- In any degree-n monomial besides the squarefree one, at least one exponent
is two or larger, so the corresponding Laurent power is nonnegative. -/
theorem repeated {a : I → ℕ} (total : ∑ j, a j = Fintype.card I)
    (h : a ≠ fun _ => 1) : ∃ i, 2 ≤ a i := by
  classical
  by_contra! small
  have all : ∀ i, a i ≤ 1 := fun i => Nat.le_of_lt_succ (small i)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have strict : ∑ j, a j < ∑ _j : I, 1 := sum_lt_sum (fun j _ => all j)
    ⟨i, mem_univ i, lt_of_le_of_ne (all i) hi⟩
  simpa [total] using strict

end Detection
#print axioms strip
#print axioms strip_all
#print axioms unique_hit
#print axioms repeated
end Freeness
