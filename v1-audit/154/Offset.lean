import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Matrix Finset
namespace Audit154

variable {I J : Type} [Fintype I] {r : ℕ}
local notation "Mat" => Matrix (Fin r) (Fin r) ℝ

/-- Sums of valid affine rows, accounting for their constant terms. -/
theorem same_trace (S : Matrix I J ℝ) (A : I → Mat) (Z : J → Mat) (μ : I → ℝ)
    (entry : ∀ i j, S i j = (A i * Z j).trace + μ i)
    (total : ∀ j k, (∑ i, S i j) = ∑ i, S i k) (j k : J) :
    ((∑ i, A i) * Z j).trace = ((∑ i, A i) * Z k).trace := by
  have eq := total j k
  simp only [entry, sum_add_distrib] at eq
  simp only [Matrix.sum_mul, trace_sum]
  exact add_right_cancel eq

/-- A nonnegative Gram pairing, without assuming the product is symmetric. -/
theorem nonneg_gram (A B : Mat) (psd : A.PosSemidef) :
    0 ≤ (A * (Bᴴ * B)).trace := by
  rw [trace_mul_cycle', ← Matrix.mul_assoc]
  exact (psd.mul_mul_conjTranspose_same B).trace_nonneg

/-- Distinct columns force strictly positive total residual slack. -/
theorem positive (S : Matrix I J ℝ) (A : I → Mat) (Z : J → Mat) (μ : I → ℝ)
    (entry : ∀ i j, S i j = (A i * Z j).trace + μ i)
    (nonneg : ∀ i j, 0 ≤ (A i * Z j).trace)
    (i : I) (j k : J) (diff : S i k < S i j) :
    0 < ((∑ i, A i) * Z j).trace := by
  rw [Matrix.sum_mul, trace_sum]
  refine Finset.sum_pos' (fun p _ => nonneg p j) ⟨i, mem_univ _, ?_⟩
  rw [entry, entry] at diff
  exact lt_of_le_of_lt (nonneg i k) (lt_of_add_lt_add_right diff)

/-- The rank-r factorization of a slack table with equal column sums.
Here B_j is a square Gram factor of the feasible column matrix. -/
theorem absorb (S : Matrix I J ℝ) (A : I → Mat) (B : J → Mat) (μ : I → ℝ)
    (psd : ∀ i, (A i).PosSemidef) (offset : ∀ i, 0 ≤ μ i)
    (entry : ∀ i j, S i j = (A i * ((B j)ᴴ * B j)).trace + μ i)
    (total : ∀ j k, (∑ i, S i j) = ∑ i, S i k)
    (different : ∃ i j k, S i k < S i j) :
    ∃ (U : I → Mat) (V : J → Mat), (∀ i, (U i).PosSemidef) ∧
      (∀ j, (V j).PosSemidef) ∧ ∀ i j, S i j = (U i * V j).trace := by
  obtain ⟨i,j,k,diff⟩ := different
  let Z := fun h => (B h)ᴴ * B h
  let H := ∑ i, A i
  let C := (H * Z j).trace
  have hC : 0 < C := positive S A Z μ entry (fun p q => nonneg_gram _ _ (psd p)) i j k diff
  have hH : H.PosSemidef := posSemidef_sum _ (fun p _ => psd p)
  refine ⟨fun p => A p + (μ p / C) • H, Z, ?_, fun q => posSemidef_conjTranspose_mul_self _, ?_⟩
  · exact fun p => (psd p).add (hH.smul (div_nonneg (offset p) hC.le))
  · intro p q
    have eq : (H * Z q).trace = C := same_trace S A Z μ entry total q j
    rw [Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul, eq, smul_eq_mul,
        div_mul_cancel₀ _ hC.ne']
    exact entry p q

/-- On the exceptional two-by-two block a feasible off-diagonal must vanish. -/
theorem pinned (t : ℝ) (psd : ∀ x y : ℝ, 0 ≤ x^2 + 2*t*x*y) : t = 0 := by
  have h := psd t (-1)
  nlinarith [sq_nonneg t]

/-- Nonnegative slack on the feasible slice need not have an affine
identity with a PSD multiplier on the whole uncompressed slice. -/
theorem no_raw (d a b c : ℝ) (hd : 0 ≤ d)
    (psd : ∀ x y : ℝ, 0 ≤ a*x^2 + 2*b*x*y + c*y^2)
    (cert : ∀ t : ℝ, t = d + a + 2*b*t) : False := by
  have ha := psd 1 0
  have zero := cert 0
  have one := cert 1
  have az : a = 0 := by linarith
  have bz : 2*b = 1 := by linarith
  have neg := psd (-c-1) 1
  rw [az, bz] at neg
  linarith

#print axioms same_trace
#print axioms nonneg_gram
#print axioms positive
#print axioms absorb
#print axioms pinned
#print axioms no_raw
end Audit154
