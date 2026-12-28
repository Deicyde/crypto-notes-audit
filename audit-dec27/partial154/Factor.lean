import Residual

/- Apply the pinned version of Lemma 5.2. The affine slacks need only
   agree with the evaluated cut slacks at the selected feasible points. -/
noncomputable section
namespace MatchingSDP.Residual
open Matrix Finset Binary
open scoped Classical

variable {V E I J W : Type} [Fintype V] [Fintype E] [Finite J]
  [AddCommGroup W] [Module ℝ W] {K : Set W} {r : ℕ}

theorem full (a b : E → V) (X : I → Finset V) (P : J → Finset E)
    (R : J → Finset V) (x : J → E → ℝ) (δ : ℝ)
    (form : HasFormulation K r) (obj : I → W →ᵃ[ℝ] ℝ) (y : J → W)
    (valid : ∀ i, ∀ z ∈ K, 0 ≤ obj i z) (mem : ∀ j, y j ∈ K)
    (eval : ∀ i j, obj i (y j) = (∑ e ∈ cross a b (X i), x j e) - 1)
    (hx : ∀ j e, 0 ≤ x j e)
    (free : ∀ j, ∀ v ∈ R j, ∀ e ∈ P j, a e ≠ v ∧ b e ≠ v)
    (star : ∀ j, ∀ v ∈ R j, 1 ≤ degree a b (x j) v)
    (near : ∀ j, 2 * (∑ e, paid (P j) (x j) e) ≤ (R j).card + 2 * δ) :
    HasPsdFactorization
      (of fun i j => ((X i ∩ R j).card : ℝ) - 1 + 2 * δ +
        ∑ e ∈ cross a b (X i) ∩ P j, x j e)
      (r + 2 + Fintype.card E + Fintype.card V) := by
  let extra (j : J) := ((R j).card : ℝ) + 2 * δ - 2 * ∑ e, paid (P j) (x j) e
  have h := (((form.hasPsdFactorization obj y valid mem).add
    (subset_terms (fun i => internal a b (X i)) (fun j e => 2 * paid (P j) (x j) e)
      (fun j e => mul_nonneg zero_le_two (paid_nonneg _ (hx j) e)))).add
    (subset_terms (fun i => univ \ X i) (fun j => excess a b (P j) (R j) (x j))
      (fun j => excess_nonneg a b _ _ _ (hx j) (free j) (star j)))).add
    (one_product (fun _ : I => 1) extra (fun _ => zero_le_one) (fun j => sub_nonneg.mpr (near j)))
  rw [show r + 2 + Fintype.card E + Fintype.card V =
    r + 1 + Fintype.card E + Fintype.card V + 1 by omega]
  convert h using 1
  ext i j
  simp only [Matrix.add_apply, of_apply, one_mul, extra, eval]
  exact (correction a b (X i) (P j) (R j) (x j) δ).symm

omit [Fintype V] in
theorem planted (a b : E → V) (X R : Finset V) (P : Finset E) (x : E → ℝ)
    (δ : ℝ) (none : ∀ e ∈ P, a e ∈ X ↔ b e ∈ X) :
    ((X ∩ R).card : ℝ) - 1 + 2 * δ + (∑ e ∈ cross a b X ∩ P, x e) =
      ((X ∩ R).card : ℝ) - 1 + 2 * δ := by
  have empty : cross a b X ∩ P = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e h
    obtain ⟨c,p⟩ := mem_inter.mp h
    exact (mem_filter.mp c).2 (none e p)
  rw [empty, sum_empty, add_zero]

#print axioms full
#print axioms planted
end MatchingSDP.Residual
