import ShiftConjugacy.Signs.Definitions
import ShiftConjugacy.DimensionModules.Vectors

/-!
A signed representative of the identity can fail the matrix predicate
at *every* lag. All predicates and module maps are upstream's.
-/
namespace Representative
open ShiftConjugacy Matrix Polynomial

abbrev M := Matrix (Fin 4) (Fin 4) ℤ
def graph : Mat 4 := !![1,1,0,0; 1,1,0,0; 0,0,1,1; 0,0,1,1]
def A : M := toInt graph
def R : M := !![1,0,1,-1; 0,1,-1,1; 0,0,1,0; 0,0,0,1]
def invR : M := !![1,0,-1,1; 0,1,1,-1; 0,0,1,0; 0,0,0,1]

theorem represents_identity :
    Represents [R] (LinearEquiv.refl ℤ[X] (DimensionModule graph)) := by
  have same : generator graph 0 2 = generator graph 0 3 := by
    rw [generator_succ graph 0 2, generator_succ graph 0 3]
    rfl
  intro i
  fin_cases i <;> simp [R, Fin.sum_univ_succ, same]

theorem left : A * R = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem right : R * A = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem twice : A * A = (2 : ℤ) • A := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem invertible : invR * R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem power (n : ℕ) : A ^ (n+1) = (2 : ℤ) ^ n • A := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ A (n+1), ih, Matrix.smul_mul, twice, smul_smul, pow_succ]

theorem signed (n : ℕ) : IsShiftEquivalence A A R (A ^ (n+1)) (n+1) where
  AR := left.trans right.symm
  BS := (pow_succ' A (n+1)).symm.trans (pow_succ A (n+1))
  RS := by rw [power, Matrix.mul_smul, right]
  SR := by rw [power, Matrix.smul_mul, left]

theorem realizable : RealizableBySteps A A R := by
  refine ⟨1, ?_⟩
  rw [pow_one, left]
  simpa using Steps.pow (show Nonneg A from nonneg_toInt graph) 1

theorem rejected (n : ℕ) (S : M) (h : IsShiftEquivalence A A R S (n+1)) :
    ¬ Filtered R S := by
  have eq : S = A ^ (n+1) := by
    have t := congrArg (invR * ·) (h.RS.trans (signed n).RS.symm)
    simpa only [← Matrix.mul_assoc, invertible, Matrix.one_mul] using t
  subst S
  intro ok
  have edge : (A ^ (n+1)) 2 2 ≠ 0 := by
    rw [power, Matrix.smul_apply]
    exact mul_ne_zero (by positivity) (by decide)
  have impossible := ok.1.1 0 2 2 (by decide) edge
  rw [(signed n).RS, power, Matrix.smul_apply, show A 0 2 = 0 by decide, smul_zero] at impossible
  exact impossible rfl

theorem accepted (n : ℕ) : Filtered (1 : M) (A ^ (n+1)) := by
  have support (i j : Fin 4) : (A ^ (n+1)) i j ≠ 0 ↔ A i j ≠ 0 := by
    rw [power, Matrix.smul_apply]
    simp
  have transitive : ∀ i j k, (A ^ (n+1)) i j ≠ 0 → (A ^ (n+1)) j k ≠ 0 →
      (A ^ (n+1)) i k ≠ 0 := by
    simp only [support]
    intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  unfold Filtered NoNewPaths
  rw [Matrix.one_mul, Matrix.mul_one]
  refine ⟨⟨?_, transitive⟩, ⟨?_, transitive⟩⟩
  · intro i j k hij hjk
    have : i = j := by by_contra h; simp [h] at hij
    exact this.symm ▸ hjk
  · intro i j k hij hjk
    have : j = k := by by_contra h; simp [h] at hjk
    exact this ▸ hij

#print axioms represents_identity
#print axioms signed
#print axioms realizable
#print axioms rejected
#print axioms accepted
end Representative
