import CliqueToHypergraph.Statements
import Shared.LinearAlgebra.GrowthTactic

/-!
Recheck the exact quantifier order of the extension of Theorem 1.5.
These proofs use the original problems and no particular reduction.
-/
noncomputable section
namespace CliqueToHypergraph.Audit
open Filter Topology

def Fails (P C n : ℕ) (t : ℝ) (s : ℕ) : Prop :=
  ¬ Findable n s (withDenseSubhypergraph P t) (n ^ C) 0.95

/-- The constant is chosen AFTER fixing the polynomial gate budget. -/
def Window (P C : ℕ) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, |t| ≤ d → ∀ s : ℕ,
    (n : ℝ) ^ (1/3 : ℝ) ≤ s → s ≤ d * √n → Fails P C n t s

theorem constant_window (claim : CliqueToVanishingBias) (hard : PlantedCliqueAssumption)
    (P C : ℕ) (hp : 2 ≤ P) : Window P C := by
  classical
  by_contra none
  have easy (j : ℕ) : ∃ n ≥ j, ∃ t : ℝ, |t| ≤ 1 / (j+1) ∧ ∃ s : ℕ,
      (n : ℝ) ^ (1/3 : ℝ) ≤ s ∧ s ≤ 1 / (j+1) * √n ∧ ¬ Fails P C n t s := by
    by_contra! all
    exact none ⟨_, by positivity, eventually_atTop.2 ⟨j, all⟩⟩
  choose N late t bias s low high wins using easy
  let θ (n : ℕ) := if h : ∃ j, N j = n then t h.choose else 0
  let size (n : ℕ) := if h : ∃ j, N j = n then s h.choose else ⌈(n : ℝ) ^ (1/3 : ℝ)⌉₊
  have small (ε : ℝ) (pos : 0 < ε) :
      ∀ᶠ n : ℕ in atTop, |θ n| ≤ ε ∧ size n ≤ ε * √n := by
    obtain ⟨J, hJ⟩ := exists_nat_gt (1 / ε)
    have tiny : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1/3 : ℝ) + 1 ≤ ε * √n := by growth
    filter_upwards [tiny, eventually_gt_atTop ((Finset.range J).sup N)] with n tiny beyond
    by_cases h : ∃ j, N j = n
    · have hj : (J : ℝ) ≤ h.choose := Nat.cast_le.2 <| not_lt.1 fun lt =>
        beyond.not_ge (h.choose_spec.ge.trans (Finset.le_sup (Finset.mem_range.2 lt)))
      have e : 1 / ((h.choose : ℝ)+1) ≤ ε :=
        (one_div_le (by positivity) pos).2 (by linarith)
      simp only [θ, size, dite_eq_left h]
      have bound := high h.choose
      rw [h.choose_spec] at bound
      exact ⟨(bias _).trans e, bound.trans (mul_le_mul_of_nonneg_right e (Real.sqrt_nonneg _))⟩
    · simp only [θ, size, dite_eq_right h, abs_zero]
      exact ⟨pos.le, (Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) ^ (1/3 : ℝ) by positivity)).le.trans tiny⟩
  have tend : Tendsto θ atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε pos => ?_
    filter_upwards [small (ε/2) (by positivity)] with n hn
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt hn.1 (by linarith)
  have bottom : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1/3 : ℝ) ≤ size n := by
    filter_upwards with n
    by_cases h : ∃ j, N j = n
    · simp only [size, dite_eq_left h]
      have hv := low h.choose
      rw [h.choose_spec] at hv
      exact hv
    · simp only [size, dite_eq_right h]
      exact Nat.le_ceil _
  have little : (fun n => (size n : ℝ)) =o[atTop] fun n => √n := by
    refine Asymptotics.isLittleO_iff.2 fun ε pos => ?_
    filter_upwards [small ε pos] with n hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact hn.2
  obtain ⟨j, never⟩ := eventually_atTop.1 (claim hard P hp θ tend size bottom little C)
  have h : ∃ i, N i = N j := ⟨j, rfl⟩
  have bad := wins h.choose
  rw [h.choose_spec] at bad
  apply bad
  have out := never (N j) (late j)
  simpa only [θ, size, dite_eq_left h, Fails] using out

theorem extension_iff :
    CliqueToVanishingBias ↔
      (PlantedCliqueAssumption → ∀ P ≥ 2, ∀ C, Window P C) := by
  constructor
  · exact fun claim hard P hp C => constant_window claim hard P C hp
  · intro windows hard P hp θ fade s low little C
    obtain ⟨d, pos, never⟩ := windows hard P hp C
    filter_upwards [never, Metric.tendsto_nhds.mp fade d pos, low, little.bound pos] with
        n never ht floorS hs
    rw [Real.dist_eq, sub_zero] at ht
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hs
    exact never _ ht.le _ floorS hs

theorem top_gap (t s q : ℝ)
    (gap : q ≤ t / 100) (signal : t / 2 ≤ s) :
    t * 49 / 100 ≤ s - q := by linarith

/-- After scaling the principal direction by column norm, the Rayleigh
    quotient gives squared overlap at least s/4 with the signal. -/
theorem overlap {s r θ err eigenvalue mass corr : ℝ} (hs : 0 < s) (ht : 0 < θ)
    (large : s / 2 ≤ r) (small : err ≤ θ*s / 100)
    (top : θ*r - err ≤ eigenvalue)
    (mass_bound : (99/100)*eigenvalue - err / 100 ≤ mass)
    (test : mass ≤ θ*corr + err) : s / 4 ≤ corr := by
  apply le_of_mul_le_mul_left _ ht
  linarith [mul_le_mul_of_nonneg_left large ht.le, mul_pos ht hs]

/-- Sign test after squaring, with disjoint guaranteed success regions. -/
theorem threshold {θ x s : ℝ} (ht : 0 < θ) (hs : 0 < s)
    (separated : |x| ≤ θ * √s / 8 ∨ θ * √s * 3 / 8 ≤ |x|) :
    (θ^2 * s ≤ 16 * x^2 ↔ θ * √s * 3 / 8 ≤ |x|) := by
  have positive : 0 < θ * √s := by positivity
  have sq : (θ * √s)^2 = θ^2 * s := by rw [mul_pow, Real.sq_sqrt hs.le]
  have ax := sq_abs x
  rcases separated with h|h
  · have a : |x| < θ * √s * 3 / 8 := by linarith
    have b := mul_pos (show 0 < θ * √s - 4 * |x| by linarith)
      (show 0 < θ * √s + 4 * |x| by positivity)
    exact iff_of_false (by nlinarith) (not_le.mpr a)
  · have b := mul_pos (show 0 < 4 * |x| - θ * √s by linarith)
      (show 0 < 4 * |x| + θ * √s by positivity)
    exact iff_of_true (by nlinarith) h

#print axioms constant_window
#print axioms extension_iff
#print axioms top_gap
#print axioms overlap
#print axioms threshold
end CliqueToHypergraph.Audit
end
