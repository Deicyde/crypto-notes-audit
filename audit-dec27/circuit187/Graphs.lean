import AverageThreeSum.Statements
import Shared.LinearAlgebra.GrowthTactic
import Shared.LinearAlgebra.Logb
import Cutoff

/-! A single cutoff in the circuit branches of 7.2 and 7.8.
Use the slack in the strict bound on τ, keeping τ itself fixed.
The conclusion is about existence. It supplies no oracle procedure. -/

noncomputable section
namespace AverageThreeSum.Audit
open Filter

abbrev PlantedGraph (k : ℕ) (P : ℕ → ℕ) [∀ n, NeZero (P n)] (n : ℕ) :=
  plantedRecovery (cliqueWeight (ZMod (P n)) k n)

theorem graph_fits {b ρ a : ℝ} {P : ℕ → ℕ} [∀ n, NeZero (P n)]
    (order : OrderBetween b ρ P) (k : ℕ) (big : 2 < a) :
    Fits (PlantedGraph k P) a := by
  obtain ⟨m,hm⟩ := exists_nat_gt ρ
  have room : ∀ᶠ n : ℕ in atTop,
      ((k * (k * (1 + n * (n * ((m + 1) * (Nat.log 2 n + 1))))) +
        (1 + k * (Nat.log 2 n + 1)) : ℕ) : ℝ) ≤ (n : ℝ) ^ a := by growth
  filter_upwards [order.upper (m - ρ) (sub_pos.mpr hm),room] with n large budget
  rw [show ρ + ((m : ℝ) - ρ) = m by ring, Real.rpow_natCast] at large
  have poly : P n ≤ n ^ m := by exact_mod_cast large
  have bits : (P n - 1).size ≤ (m + 1) * (Nat.log 2 n + 1) := by
    have logs := (Nat.log_mono_right (b := 2) poly).trans
      (Nat.log_pow_le (by decide : 1 < 2) n m)
    have width := (Nat.size_le_size (Nat.sub_le (P n) 1)).trans
      (Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (P n)))
    rw [Nat.succ_mul]
    exact width.trans (Nat.add_le_add logs (show 1 ≤ Nat.log 2 n + 1 from Nat.le_add_left 1 _))
  have index : (n - 1).size ≤ Nat.log 2 n + 1 :=
    (Nat.size_le_size (Nat.sub_le n 1)).trans
      (Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n))
  change k * (k * (1 + n * (n * (P n - 1).size))) + (1 + k * (n - 1).size) ≤ _
  exact (Nat.add_le_add (Nat.mul_le_mul_left k (Nat.mul_le_mul_left k
    (Nat.add_le_add_left (Nat.mul_le_mul_left n (Nat.mul_le_mul_left n bits)) 1)))
    (Nat.add_le_add_left (Nat.mul_le_mul_left k index) 1)).trans (Nat.le_floor budget)

/-- Enlarge only the incoming exponent, by an arbitrarily small amount. -/
theorem graph_common {k : ℕ} {b ρ a x τ ι : ℝ} {P : ℕ → ℕ} [∀ n, NeZero (P n)]
    {Q : ℕ → Problem} (order : OrderBetween b ρ P) (pos : 0 < ι) (low : 2 ≤ a)
    (h : ∃ a' > a, Reduces .size Q τ (PlantedGraph k P) a' x ι) :
    Common Q τ (PlantedGraph k P) a x ι := by
  obtain ⟨a',lt,reduces⟩ := h
  exact common_of_matching reduces (graph_fits order k (low.trans_lt lt)) (fun _ => none)
    pos lt.le (Filter.Eventually.of_forall fun _ _ => rfl)

theorem triangles_common (h : PlantedTriangles)
    (α ρ ξ x τ : ℝ) (ι : ℚ) (P : ℕ → ℕ) [∀ n, NeZero (P n)] (pos : 0 < α)
    (thin : ThinProducts α) (three : 3 ≤ ρ) (order : OrderBetween 3 ρ P) (le : ξ ≤ 1)
    (nonneg : 0 ≤ x) (link : 0 < ι) (small : ι * (1 + ρ / α) < 1)
    (bound : 3 - ι * (ξ - 4 * x) / 2 < τ) (c : ℕ) :
    Common (allEdgesTriangle c) τ (PlantedGraph 3 P) (3 - ξ) x ι := by
  obtain ⟨δ,positive,room⟩ := exists_pos_mul_lt (sub_pos.mpr bound) ((ι : ℝ) / 2)
  refine graph_common order (by exact_mod_cast link) (by linarith)
    ⟨3 - (ξ - δ),by linarith,?_⟩
  exact h .size α ρ (ξ - δ) x τ ι P pos thin three order (by linarith) nonneg link small
    (by linarith only [room]) c

theorem cliques_common (h : PlantedCliques)
    (k : ℕ) (α ρ ξ x τ : ℝ) (ι : ℚ) (P : ℕ → ℕ) [∀ n, NeZero (P n)] (hk : 0 < k)
    (dvd : 3 ∣ k) (pos : 0 < α) (thin : ThinProducts α) (large : k ≤ ρ)
    (order : OrderBetween k ρ P) (le : ξ ≤ k - 2) (nonneg : 0 ≤ x) (link : 0 < ι)
    (small : ι * (1 + 3 * ρ / (k * α)) < 1)
    (bound : k - ι * (ξ - (k + 1) * x) / 2 < τ) (c : ℕ) :
    Common (zeroWeightClique k c) τ (PlantedGraph k P) (k - ξ) x ι := by
  obtain ⟨δ,positive,room⟩ := exists_pos_mul_lt (sub_pos.mpr bound) ((ι : ℝ) / 2)
  refine graph_common order (by exact_mod_cast link) (by linarith)
    ⟨(k : ℝ) - (ξ - δ),by linarith,?_⟩
  exact h .size k α ρ (ξ - δ) x τ ι P hk dvd pos thin large order (by linarith) nonneg
    link small (by linarith only [room]) c

#print axioms graph_fits
#print axioms graph_common
#print axioms triangles_common
#print axioms cliques_common
end AverageThreeSum.Audit
