import Clifford
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Arithmetic of the converse and the two-dimensional middle block. -/

namespace Rank208.Sizes
open Clifford

/-- Four times each original generator in the orthogonal coordinates a,c,p,q. -/
def roots : List (ℤ × ℤ × ℤ × ℤ) := [(4,0,0,0),(-2,-2,2,0),(0,4,0,0),(0,-2,-1,1)]

def norm (v : ℤ × ℤ × ℤ × ℤ) := v.1^2 + v.2.1^2 + 2*v.2.2.1^2 + 10*v.2.2.2^2

theorem back : ∀ i : Fin 4, ∀ j : Fin 4, i ≤ j →
    norm (((roots.drop i.val).take (j.val+1-i.val)).sum) = 16 := by
  decide +kernel

section
variable {K : Type*} [Field K]

theorem split (h : (2:K) ≠ 0) (a : K) (ha : a^2 = -2) (z : K) :
    ∃ x y : K, x^2 + 2*y^2 = z := by
  have na : a ≠ 0 := by
    intro e
    rw [e, sq, zero_mul,eq_neg_iff_add_eq_zero,zero_add] at ha
    exact h ha
  refine ⟨(1+z)/2, (1-z)/(2*a), ?_⟩
  field_simp
  linear_combination (z-1)^2 * ha

abbrev M (K : Type*) := Matrix (Fin 2) (Fin 2) K

def companion : M K := !![0,-2;1,0]
def mate (x y : K) : M K := !![x,2*y;y,-x]

theorem conic (x y : K) (h : x^2 + 2*y^2 = -10) :
    (companion : M K)^2 = -2 ∧ (mate x y)^2 = -10 ∧ J companion (mate x y) = 0 := by
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [J,companion,mate,Matrix.mul_apply,Fin.sum_univ_two,Matrix.ofNat_apply,pow_two]
  all_goals first | ring1 | linear_combination h

theorem forced (u : M K) (h : J companion u = 0) (e : u^2 = -10) :
    ∃ x y : K, u = mate x y ∧ x^2 + 2*y^2 = -10 := by
  have h1 := congrArg (fun w : M K => w 0 0) h
  have h2 := congrArg (fun w : M K => w 1 0) h
  have h3 := congrArg (fun w : M K => w 0 0) e
  norm_num [J,companion,Matrix.mul_apply,Fin.sum_univ_two,Matrix.ofNat_apply,pow_two,Matrix.vecMul,dotProduct] at h1 h2 h3
  refine ⟨u 0 0,u 1 0,?_,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [mate]
    all_goals first | linear_combination h1 | linear_combination h2
  · linear_combination h3 - (u 1 0)*h1

end
#print axioms back
#print axioms split
#print axioms conic
#print axioms forced
end Rank208.Sizes
