import Fourier

/-! The matrix version of the finite filter. The semigroup law needed
below is the ordinary rule for multiplying powers of one transition matrix. -/
noncomputable section
namespace Clock164
open Finset
open scoped ComplexConjugate

theorem slice (D t i : ℕ) (f : ℕ → ℂ) :
    (∑ j ∈ range D, if t+i+(j+1) = D then f (i+(j+1)) else 0) =
       if i < D-t then f (D-t) else 0 := by
  by_cases hi : i < D-t
  · simp only [hi,ite_true]
    rw [sum_eq_single (D-t-i-1)]
    · rw [show i+(D-t-i-1+1) = D-t by omega, show t+i+(D-t-i-1+1) = D by omega]
      simp
    · intro j _ ne
      simp [show t+i+(j+1) ≠ D by omega]
    · intro bad
      exact False.elim (bad (mem_range.mpr (by omega)))
  · simp only [hi,ite_false]
    exact sum_eq_zero fun j _ => by simp [show t+i+(j+1) ≠ D by omega]

theorem collapse (D t h : ℕ) (f : ℕ → ℂ) :
    (∑ i ∈ range h, ∑ j ∈ range D, if t+i+(j+1) = D then f (i+(j+1)) else 0) =
    ((min h (D-t) : ℕ) : ℂ) * f (D-t) := by
  have sub : {i ∈ range h | i < D-t} = range (min h (D-t)) := by
    ext i
    simp [lt_min_iff]
  simp only [slice]
  rw [← sum_filter,sub,sum_const,card_range,nsmul_eq_mul]

namespace Circle
variable {Q : Type} [Fintype Q] {M : ℕ} (z : Circle M)
variable (p : ℕ → Q → Q → ℝ)

/-- The normalization by Mh is left outside the finite sums. -/
def coefficient (D h k : ℕ) (u v : Q) :=
  ∑ w, z.charAt k 1 * conj (z.charAt k D) *
    z.block k h (fun i => p i u w) * z.block k D (fun j => p (j+1) w v)

theorem invert (u v : Q) (D h t : ℕ) (small : D < M)
    (room : ∀ i < h, ∀ j < D, t+1+i+j < M)
    (compose : ∀ i b, ∑ w, p i u w * p b w v = p (i+b) u v) :
    (∑ k ∈ range M, z.charAt k t * z.coefficient p D h k u v) =
      (M:ℂ) * (((min h (D-t) : ℕ) : ℂ) * (p (D-t) u v : ℂ)) := by
  have per (w : Q) :
      (∑ k ∈ range M, z.charAt k t * (z.charAt k 1 * conj (z.charAt k D) *
        z.block k h (fun i => p i u w) * z.block k D (fun j => p (j+1) w v))) =
      (M:ℂ) * ∑ i ∈ range h, ∑ j ∈ range D,
        if t+i+(j+1) = D then (p i u w:ℂ) * (p (j+1) w v:ℂ) else 0 := by
    simpa only [z.add _ t 1, mul_assoc] using
      (z.filter t D h small room (fun i => p i u w) (fun j => p (j+1) w v))
  simp only [coefficient,mul_sum]
  rw [sum_comm]
  simp_rw [per]
  rw [← mul_sum,sum_comm]
  refine congrArg ((M:ℂ) * ·) ?_
  rw [← collapse D t h (fun s => (p s u v:ℂ))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : t+i+(j+1) = D
  · simpa only [e,ite_true,Complex.ofReal_sum,Complex.ofReal_mul] using
      congrArg Complex.ofReal (compose i (j+1))
  simp [e]

#print axioms slice
#print axioms collapse
#print axioms invert
end Circle
end Clock164
end
