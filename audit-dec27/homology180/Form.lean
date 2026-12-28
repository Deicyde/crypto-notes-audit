
/-! Appended to the pinned declarations by bundle.py. -/
namespace MappingClasses.Hardness.Audit180
open Finset Sum Pi Edge180
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem row (a : ι × ι → ℤ) (i : ι) :
    onNeck rowOrColumn a (inl i) = ∑ j, a (i,j) := by
  simp [onNeck, Fintype.sum_sum_type, Fintype.sum_prod_type, rowOrColumn, onHole]
  rw [sum_comm]
  simp

theorem col (a : ι × ι → ℤ) (j : ι) :
    onNeck rowOrColumn a (inr j) = -(∑ i, a (i,j)) := by
  simp [onNeck, Fintype.sum_sum_type, Fintype.sum_prod_type, rowOrColumn, onHole, sum_neg_distrib]

abbrev Features (ι : Type) := (ι ⊕ ι) ⊕ (ι × ι)
def measure (a : ι × ι → ℤ) : Features ι → ℤ := Sum.elim (onNeck rowOrColumn a) a
def weights (D : ι × ι → ℕ) : Features ι → ℤ :=
  Sum.elim (Sum.elim (fun _ => 1) (fun _ => 2)) (fun e => D e)

theorem expand (D : ι × ι → ℕ) (a : ι × ι → ℤ) :
    matrixForm D a a = energy (weights D) (measure a) := by
  simp [matrixForm, form, energy, measure, weights, Fintype.sum_sum_type, twists, onHole]

theorem positive (G : GraphCode) (n : ℕ) (i : Features (Fin n)) :
    0 < weights (graphMatrix G n) i := by
  rcases i with (i|i)|i
  · exact Int.zero_lt_one
  · exact (show (0 : ℤ) < 2 by decide)
  · change (0 : ℤ) < graphMatrix G n i
    have := (graphMatrix_bounds (G := G) i).1
    omega

theorem separated (G : GraphCode) (n : ℕ) (a : Fin n × Fin n → ℤ) (nonzero : a ≠ 0) :
    9 ≤ matrixForm (graphMatrix G n) a a := by
  let D := graphMatrix G n
  have ge (e) := (graphMatrix_bounds (G := G) (n := n) e).1
  have pos : 0 < matrixForm D a a := by
    rw [expand, energy]
    obtain ⟨e,h⟩ : ∃ e, a e ≠ 0 := Function.ne_iff.mp nonzero
    apply sum_pos' (fun i _ => mul_nonneg (positive G n i).le (mul_self_nonneg _))
    exact ⟨inr e,mem_univ _,mul_pos (positive G n _) (mul_self_pos.mpr h)⟩
  by_contra! small
  obtain ⟨e,s,sign,rfl⟩ := eq_single_of_short ge pos (by omega)
  rw [matrixForm_single] at small
  have := ge e
  rcases sign with rfl|rfl <;> simp [gram] at small <;> omega

#print axioms row
#print axioms col
#print axioms expand
#print axioms positive
#print axioms separated
end MappingClasses.Hardness.Audit180
