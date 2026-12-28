import MatrixCase
import Scalar

namespace Aff148
open Scalar148 (pairZ)

/-- Numerators of the two face coefficients, with denominator 4 times the matrix size. -/
theorem faces :
    pairZ (fun x => (P x).rank) false = 3 ∧ pairZ (fun x => (P x).rank) true = -2 := by
  simp only [pairZ,profile]
  decide

theorem distinct :
    pairZ (fun x => (P x).rank) false ≠ pairZ (fun x => (P x).rank) true ∧
    (pairZ (fun x => (P x).rank) false).natAbs ≠ (pairZ (fun x => (P x).rank) true).natAbs := by
  rw [faces.1,faces.2]
  decide

/-- This includes arbitrary signed coefficients and does not require normalization. -/
theorem no_common_sum (k : ℕ) (g : Fin k → Point → Bool)
    (good : ∀ i, HasCubeDegreeLE (fun x => ((g i x).toNat : F)) 2)
    {K : Type} [Field K] [CharZero K] (w : Fin k → K) :
    ¬ ∀ z, (pairZ (fun x => (P x).rank) z : K) =
      ∑ i, w i * (pairZ (fun x => (g i x).toNat) z : K) := by
  intro eq
  apply distinct.1
  apply Int.cast_injective (α:=K)
  rw [eq,eq]
  exact Finset.sum_congr rfl fun i _ => by rw [Scalar148.pinned (g i) (good i)]

#print axioms faces
#print axioms distinct
#print axioms no_common_sum
end Aff148
