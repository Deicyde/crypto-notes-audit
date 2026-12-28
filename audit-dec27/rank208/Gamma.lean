import Clifford
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! Sharpness over the complex numbers. Five Pauli matrices in the
order X ⊗ I, Y ⊗ I, Z ⊗ X, Z ⊗ Y, Z ⊗ Z give a chain of four
normalized differences. All ten intervals telescope. -/

noncomputable section
namespace Rank208.Clifford
open Complex (I)

abbrev M4 := Matrix (Fin 4) (Fin 4) ℂ

def g1 : M4 :=
  !![0, 0, 1, 0;
     0, 0, 0, 1;
     1, 0, 0, 0;
     0, 1, 0, 0]

def g2 : M4 :=
  !![0, 0, -I, 0;
     0, 0, 0, -I;
     I, 0, 0, 0;
     0, I, 0, 0]

def g3 : M4 :=
  !![0, 1, 0, 0;
     1, 0, 0, 0;
     0, 0, 0, -1;
     0, 0, -1, 0]

def g4 : M4 :=
  !![0, -I, 0, 0;
     I, 0, 0, 0;
     0, 0, 0, I;
     0, 0, -I, 0]

def g5 : M4 :=
  !![1, 0, 0, 0;
     0, -1, 0, 0;
     0, 0, -1, 0;
     0, 0, 0, 1]

theorem sq1 : g1 ^ 2 = 1 := by
  ext1 i j
  simp only [pow_two, Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [g1]

theorem sq2 : g2 ^ 2 = 1 := by
  ext1 i j
  simp only [pow_two, Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [g2]

theorem sq3 : g3 ^ 2 = 1 := by
  ext1 i j
  simp only [pow_two, Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [g3]

theorem sq4 : g4 ^ 2 = 1 := by
  ext1 i j
  simp only [pow_two, Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [g4]

theorem sq5 : g5 ^ 2 = 1 := by
  ext1 i j
  simp only [pow_two, Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [g5]

theorem anti12 : J g1 g2 = 0 := by
  ext1 k l
  simp only [J, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases k <;> fin_cases l <;> simp [g1,g2]

theorem anti13 : J g1 g3 = 0 := by
  ext1 k l
  simp only [J, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases k <;> fin_cases l <;> simp [g1,g3]

theorem anti14 : J g1 g4 = 0 := by
  ext1 k l
  simp only [J, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases k <;> fin_cases l <;> simp [g1,g4]

theorem anti15 : J g1 g5 = 0 := by
  ext1 k l
  simp only [J, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases k <;> fin_cases l <;> simp [g1,g5]

theorem anti23 : J g2 g3 = 0 := by
  ext1 k l
  simp only [J, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases k <;> fin_cases l <;> simp [g2,g3]

theorem anti24 : J g2 g4 = 0 := by
  ext1 k l
  simp only [J, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases k <;> fin_cases l <;> simp [g2,g4]

theorem anti25 : J g2 g5 = 0 := by
  ext1 k l
  simp only [J, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases k <;> fin_cases l <;> simp [g2,g5]

theorem anti34 : J g3 g4 = 0 := by
  ext1 k l
  simp only [J, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases k <;> fin_cases l <;> simp [g3,g4]

theorem anti35 : J g3 g5 = 0 := by
  ext1 k l
  simp only [J, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases k <;> fin_cases l <;> simp [g3,g5]

theorem anti45 : J g4 g5 = 0 := by
  ext1 k l
  simp only [J, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases k <;> fin_cases l <;> simp [g4,g5]

def scale : ℂ := (Real.sqrt (1/2) : ℝ)
def step (x y : M4) := scale • (x-y)

theorem scale_sq : scale^2 + scale^2 = 1 := by
  rw [scale, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/2)]
  norm_num

theorem telescopes (x y z : M4) : step x y + step y z = step x z := by
  unfold step
  rw [← smul_add, sub_add_sub_cancel]

theorem step_sq {x y : M4} (hx : x^2 = 1) (hy : y^2 = 1) (anti : J x y = 0) :
    (step x y)^2 = 1 := by
  have hd : (x-y)^2 = 1 + 1 := by
    calc
      _ = x^2 + y^2 - J x y := by unfold J; noncomm_ring
      _ = _ := by rw [hx,hy,anti,sub_zero]
  rw [step, smul_pow, hd, smul_add, ← add_smul, scale_sq, one_smul]

theorem gamma_intervals :
    Intervals (step g1 g2) (step g2 g3) (step g3 g4) (step g4 g5) := by
  constructor
  · exact step_sq sq1 sq2 anti12
  · exact step_sq sq2 sq3 anti23
  · exact step_sq sq3 sq4 anti34
  · exact step_sq sq4 sq5 anti45
  · rw [telescopes]
    exact step_sq sq1 sq3 anti13
  · rw [telescopes]
    exact step_sq sq2 sq4 anti24
  · rw [telescopes]
    exact step_sq sq3 sq5 anti35
  · rw [telescopes, telescopes]
    exact step_sq sq1 sq4 anti14
  · rw [telescopes, telescopes]
    exact step_sq sq2 sq5 anti25
  · rw [telescopes, telescopes, telescopes]
    exact step_sq sq1 sq5 anti15

theorem gamma_exists : ∃ a b c d : Matrix (Fin 4) (Fin 4) ℂ, Intervals a b c d :=
  ⟨_,_,_,_,gamma_intervals⟩

#print axioms scale_sq
#print axioms telescopes
#print axioms step_sq
#print axioms gamma_intervals
#print axioms gamma_exists

end Rank208.Clifford
end
