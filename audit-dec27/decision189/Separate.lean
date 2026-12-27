import TwoRelators.Definitions.Presentations

/-! Each relator of the original balanced pair can hold while the other fails.
The word may be arbitrary, even one outside the algorithm's range. -/

namespace TwoRelators.Audit

abbrev C (m : ℕ) := Multiplicative (ZMod m)
abbrev F := FreeGroup (Fin 2)
noncomputable def keepP : F →* C 2 :=
  FreeGroup.lift ![Multiplicative.ofAdd 1, 1]
noncomputable def keepT : F →* C 3 :=
  FreeGroup.lift ![1, Multiplicative.ofAdd 1]

private theorem involution (x : C 2) : x ^ 2 = 1 := by
  change Multiplicative.toAdd (x ^ 2) = (0 : ZMod 2)
  rw [toAdd_pow, nsmul_eq_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
private theorem cube (x : C 3) : x ^ 3 = 1 := by
  change Multiplicative.toAdd (x ^ 3) = (0 : ZMod 3)
  rw [toAdd_pow, nsmul_eq_mul, show ((3 : ℕ) : ZMod 3) = 0 by decide, zero_mul]

theorem detectSecond (n : ℕ) (W : Word 2) :
    keepP (balancedRelators n W 0) = 1 ∧ keepP (balancedRelators n W 1) ≠ 1 := by
  have he : keepP.comp (FreeGroup.lift ![FreeGroup.of (1 : Fin 2), FreeGroup.of (0 : Fin 2) ^ 2]) = 1 := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i <;> simp [keepP, involution]
  have hw := DFunLike.congr_fun he (FreeGroup.mk W)
  rw [MonoidHom.comp_apply, MonoidHom.one_apply] at hw
  constructor
  · simp [balancedRelators, keepP, involution]
  · simp only [balancedRelators, Matrix.cons_val_one, Matrix.cons_val_zero, map_div, map_pow,
      map_mul, hw, mul_one, involution, div_one]
    rw [pow_succ, involution, one_mul]
    simp [keepP]

theorem detectFirst (n : ℕ) (W : Word 2) :
    keepT (balancedRelators n W 0) ≠ 1 ∧ keepT (balancedRelators n W 1) = 1 := by
  constructor
  · simp [balancedRelators, keepT, pow_succ]
  · simp only [balancedRelators, Matrix.cons_val_one, Matrix.cons_val_zero, map_div, map_pow, cube]
    simp [keepT]

theorem distinct (n : ℕ) (W : Word 2) : balancedRelators n W 0 ≠ balancedRelators n W 1 :=
  fun h => (detectSecond n W).2 ((congrArg keepP h).symm.trans (detectSecond n W).1)

#print axioms detectSecond
#print axioms detectFirst
#print axioms distinct
end TwoRelators.Audit
