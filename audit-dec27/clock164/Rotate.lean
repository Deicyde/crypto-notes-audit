import Mathlib.Basic.Complex.BigOperators

/-! Expected phase for any fixed trace, conditional on the prefix tables.
U gives the law of the next phase for one measured delay and current phase.
The mean identity is the interface to the polygon argument. -/
namespace Clock164
open Finset
noncomputable section

variable {C : Type} [Fintype C]

structure Rotation (C : Type) [Fintype C] where
  point : C → ℂ
  wave : ℕ → ℂ
  add : ∀ a b, wave (a+b) = wave a * wave b
  base : wave 0 = 1
  shrink : ℝ
  U : ℕ → C → C → ℝ
  nonneg : ∀ t c d, 0 ≤ U t c d
  prob : ∀ t c, ∑ d, U t c d = 1
  mean : ∀ t c, ∑ d, (U t c d : ℂ) * point d = (shrink:ℂ) * wave t * point c

namespace Rotation
variable (r : Rotation C)

def weigh (out : C → ℂ) : List ℕ → C → ℂ
  | [], c => out c
  | t :: ts, c => ∑ d, (r.U t c d : ℂ) * weigh out ts d

theorem one (ts : List ℕ) (c : C) : r.weigh (fun _ => 1) ts c = 1 := by
  induction ts generalizing c with
  | nil => rfl
  | cons t ts ih =>
    simp only [weigh,ih,mul_one,← Complex.ofReal_sum,r.prob,Complex.ofReal_one]

theorem exact_mean (ts : List ℕ) (c : C) (a : ℂ) :
    r.weigh (fun s => a * r.point s) ts c =
      (r.shrink:ℂ)^ts.length * r.wave ts.sum * a * r.point c := by
  induction ts generalizing c with
  | nil => simp [weigh,r.base]
  | cons t ts ih =>
    simp only [weigh,ih,List.length_cons,List.sum_cons,r.add,pow_succ]
    let b := (r.shrink:ℂ)^ts.length * r.wave ts.sum * a
    have eq (d : C) :
        (r.U t c d:ℂ) * (b * r.point d) = b * ((r.U t c d:ℂ) * r.point d) := by ac_rfl
    change (∑ d, (r.U t c d:ℂ) * (b * r.point d)) = _
    simp only [eq,← mul_sum,r.mean]
    unfold b
    ac_rfl

theorem signed_phase (ts : List ℕ) (c : C) (start : r.point c = 1) (a : ℂ) :
    (r.weigh (fun s => a * r.point s) ts c).re =
      r.shrink^ts.length * (a * r.wave ts.sum).re := by
  rw [exact_mean,start,mul_one,mul_assoc,mul_comm (r.wave _),
    ← Complex.ofReal_pow]
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

#print axioms one
#print axioms exact_mean
#print axioms signed_phase
end Rotation
end
end Clock164
