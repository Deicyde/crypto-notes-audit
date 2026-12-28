import Variance

open Finset MeasureTheory
namespace Bisection.Reads

variable {V E : Type} [Fintype V] [Fintype E] {G : Multigraph V E} {R : ℕ}

/-- As in Transfer/Balance, with the second moment supplied separately. -/
theorem deviation (μ : Law (V → Bool)) {p x : ℝ} (red : ∀ w, μ.pr (· w = true) = p)
    (bound : (μ.variance fun c => #(reds c)) ≤ x) :
    (μ.ex fun c => |(#(reds c) : ℝ) - Fintype.card V / 2|) ≤
      |p - 1 / 2| * Fintype.card V + √x := by
  have mean : (μ.ex fun c => #(reds c)) = p * Fintype.card V := by simp [reds, Law.ex_card_filter, red, mul_comm]
  have deviation : (μ.ex fun c => |(#(reds c) : ℝ) - p * Fintype.card V|) ≤ √x := by
    refine le_of_sq_le_sq ((μ.ex_sq_le _).trans ?_) (by positivity)
    rw [Real.sq_sqrt ((μ.variance_nonneg _).trans bound)]
    simpa [Law.variance, mean] using bound
  have triangle (x : ℝ) : |x - Fintype.card V / 2| ≤ |p - 1 / 2| * Fintype.card V + |x - p * Fintype.card V| := by
    rw [show x - Fintype.card V / 2 = (p - 1 / 2) * Fintype.card V + (x - p * Fintype.card V) by ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, Nat.abs_cast])
  refine (μ.ex_mono fun c => triangle _).trans ?_
  rw [Law.ex_add, Law.ex_const]
  linarith

/-- Theorem 6.4 with a smaller cost for the deviation. The cut estimate and
deterministic rebalancing are those of Bisection.Transfer. -/
theorem bisection {col : Rule} (rule : IsLocalRule R col) (cubic : G.IsRegularOfDegree 3) :
    HasBisection G ((3 / 2 * cutProbability col + bias col) * Fintype.card V +
      √(3 / 4 * 2 ^ R * Fintype.card V) + 2) := by
  classical
  obtain ⟨col', measurable, red, cut, radius⟩ := transfer R col rule V E G cubic
  obtain ⟨μ, law⟩ := exists_law (uniforms V) measurable
  have cuts : (μ.ex fun c => #(G.cut (reds c))) ≤ 3 / 2 * cutProbability col * Fintype.card V := by
    have edges : (Fintype.card E : ℝ) = 3 / 2 * Fintype.card V := by
      linarith [show (3 * Fintype.card V : ℝ) = 2 * Fintype.card E from mod_cast three_mul_card_vertices cubic]
    have cutEdges (c : V → Bool) : G.cut (reds c) = ({e | c (G.tail e) ≠ c (G.head e)} : Finset E) := by
      ext e
      cases h : c (G.tail e) <;> simp [reds, h]
    simp only [cutEdges, Law.ex_card_filter, law]
    exact (sum_le_sum fun e _ => cut e).trans_eq (by simp [edges]; ring)
  have balanced := deviation μ (p := redProbability col) (fun w => (law _).trans (red w))
    (count_variance cubic col' measurable μ law radius)
  obtain ⟨c, good⟩ := μ.exists_le_ex fun c => #(G.cut (reds c)) + |(#(reds c) : ℝ) - Fintype.card V / 2|
  rw [Law.ex_add] at good
  exact (rebalancing V E G cubic (reds c)).mono (by rw [bias]; linarith)

theorem budget (N : ℕ) (large : 2 ^ (R + 33) ≤ N) :
    √(3 / 4 * 2 ^ R * (N : ℝ)) + 2 ≤ 0.00001 * N := by
  have a : (2 : ℝ) ^ R * 2 ^ 33 ≤ N := by rw [← pow_add]; exact_mod_cast large
  have b : (1 : ℝ) ≤ 2 ^ R := one_le_pow₀ one_le_two
  have d : √(3 / 4 * 2 ^ R * (N : ℝ)) ≤ 0.0000095 * N := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have q : 3 / 4 * (2 : ℝ) ^ R ≤ 0.0000095 ^ 2 * N := by linarith
    convert mul_le_mul_of_nonneg_right q (Nat.cast_nonneg (α := ℝ) N) using 1
    ring
  linarith

/-- Only the published parameters of the good rule are needed. -/
theorem improved (good : GoodRuleExists) (cubic : G.IsRegularOfDegree 3)
    (large : 2 ^ (2 ^ 18 + 241 + 33) ≤ Fintype.card V) :
    HasBisection G (0.1202 * Fintype.card V) := by
  obtain ⟨col, rule, cut, err⟩ := good
  apply (bisection rule cubic).mono
  have a : 3 / 2 * cutProbability col + bias col ≤ 0.12019 := by linarith
  linarith [budget _ large, mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]

set_option exponentiation.threshold 530000 in
theorem original (good : GoodRuleExists) : SmallBisections := by
  intro V E _ _ G cubic large
  have le : 2 ^ 18 + 241 + 33 ≤ (525000 : ℕ) := by decide
  exact improved good cubic ((Nat.pow_le_pow_right two_pos le).trans large)

theorem simple (good : GoodRuleExists) : SmallBisectionsOfSimpleGraphs :=
  (original good).simpleGraphs

end Bisection.Reads
