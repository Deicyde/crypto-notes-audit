import Shared.Probability.Events

/-! Note 211, Proposition 6.1. A common successful draw from the
construction, using the estimates before they are rounded up. -/

noncomputable section
namespace JointHalving

/-- An elementary estimate for the growth factor used by the proof. -/
theorem growth_bound {d : ℕ} {η : ℝ} (η0 : 0 ≤ η) (small : 2 * d * η ≤ 1) :
    (1+η)^d ≤ 1+2*d*η := by
  induction d with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ] at small ⊢
    have prev : 2 * m * η ≤ 1 := by linarith
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right (ih prev) (by linarith : 0 ≤ 1+η),
      mul_le_mul_of_nonneg_right prev η0]

/-- Keep the bound prior to replacing the growth factor by two.
The recurrence and endpoint are those of Lemma 6.2 (zero-based indices). -/
theorem sum_ranks {d : ℕ} {η r : ℝ} (r0 : 0 ≤ r) (η0 : 0 ≤ η)
    (small : 2 * d * η ≤ 1) (scale : 4 * 2 ^ d * (d * η) = 1)
    (φ : ℕ → ℝ) (ρ : Fin d → ℝ) (start : φ d = r)
    (step : ∀ i : Fin d, ρ i ≤ φ (i.val + 1) ∧ φ i.val ≤ (1 + η) * φ (i.val + 1)) :
    2 * 2 ^ d * (∑ i, ρ i) ≤ (2 * 2 ^ d + 1) * d * r := by
  have grow (m n : ℕ) (hn : n + m = d) : φ n ≤ (1 + η) ^ m * r := by
    induction m generalizing n with
    | zero => simp at hn; simp [hn, start]
    | succ m ih =>
      rw [pow_succ', mul_assoc]
      exact (step ⟨n, by omega⟩).2.trans <|
        mul_le_mul_of_nonneg_left (ih (n+1) (by omega)) (by linarith)
  have growth := growth_bound η0 small
  have each (i : Fin d) : ρ i ≤ (1+2*d*η)*r := by
    refine (step i).1.trans ((grow (d-(i.val+1)) _ (by omega)).trans ?_)
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _)).trans growth) r0
  have total : ∑ i, ρ i ≤ d*((1+2*d*η)*r) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => each i
  refine (mul_le_mul_of_nonneg_left total (by positivity : (0:ℝ) ≤ 2 * 2 ^ d)).trans_eq ?_
  linear_combination (d * r) * scale

/-- Charge the excess rank and defect against their shared budget. -/
theorem moment {D H η r ρ s t a b : ℝ} (D1 : 1 ≤ D) (H1 : 1 ≤ H)
    (scale : 4 * H * (D * η) = 1)
    (total : 2 * H * ρ ≤ (2 * H + 1) * D * r) (tri : ρ ≤ s)
    (key : (H - 1) * (s - ρ) + t ≤ H * η * ρ)
    (main : a ≤ (H - 1) * s) (rem : b ≤ t) :
    2 * H * (a + 4 * D * H * b) ≤ ((2 * H)^2 - 1) * D * r := by
  have weight : 1 ≤ 4*D*H := by nlinarith
  have excess := mul_nonneg (sub_nonneg.mpr weight)
    (mul_nonneg (sub_nonneg.mpr H1) (sub_nonneg.mpr tri))
  have joint : a + 4 * D * H * b ≤ (2*H - 1) * ρ := by
    have h1 := mul_le_mul_of_nonneg_left rem (by linarith : 0 ≤ 4 * D * H)
    have h2 := mul_le_mul_of_nonneg_left key (by linarith : 0 ≤ 4 * D * H)
    have h3 := congrArg (fun v : ℝ => v * H * ρ) scale
    linarith only [main,h1,h2,h3,excess]
  have cap := mul_le_mul_of_nonneg_left total (by linarith : 0 ≤ 2 * H - 1)
  linarith only [cap, mul_le_mul_of_nonneg_left joint (by linarith : 0 ≤ 2 * H)]

variable {Ω : Type} (μ : Law Ω)

/-- The actual event, with the two bounds imposed on a single outcome. -/
theorem common {D H r : ℝ} (D1 : 1 ≤ D) (H1 : 1 ≤ H) (r0 : 0 ≤ r)
    {a b : Ω → ℝ} (a0 : ∀ ω, 0 ≤ a ω) (b0 : ∀ ω, 0 ≤ b ω)
    (budget : 2 * H * (μ.ex a + 4 * D * H * μ.ex b) ≤ ((2 * H)^2 - 1) * D * r) :
    1 / (2*H)^2 ≤ μ.pr fun ω => a ω ≤ D * (H * 2) * r ∧ b ω ≤ r / 2 := by
  let E := fun ω => a ω ≤ D*(H*2)*r ∧ b ω ≤ r/2
  let Z := fun ω => a ω + 4*D*H*b ω
  have dp : 0 < D := by linarith
  have hp : 0 < H := by linarith
  have z0 (ω) : 0 ≤ Z ω := add_nonneg (a0 ω) (mul_nonneg (by positivity) (b0 ω))
  have ez : 2 * H * μ.ex Z ≤ ((2 * H)^2 - 1) * D * r := by
    unfold Z
    rwa [Law.ex_add, Law.ex_const_mul]
  change _ ≤ μ.pr E
  rcases r0.eq_or_lt with hr | hr
  · have eq : μ.ex Z = 0 := by
      have h := μ.ex_nonneg Z z0
      rw [← hr, mul_zero] at ez
      nlinarith
    have always : μ.pr E = 1 := by
      apply Law.pr_eq_one_iff.mpr
      intro ω hω
      have zero := (μ.ex_eq_zero_iff z0).mp eq ω hω
      unfold Z at zero
      have aeq := (add_eq_zero_iff_of_nonneg (a0 ω)
        (mul_nonneg (by positivity : 0 ≤ 4*D*H) (b0 ω))).mp zero
      have beq := (mul_eq_zero.mp aeq.2).resolve_left (by positivity)
      simp [E, aeq.1, beq, ← hr]
    rw [always, div_le_iff₀ (by positivity)]
    nlinarith
  have fail : (μ.pr fun ω => ¬ E ω) ≤ μ.ex Z / (2*H*D*r) := by
    refine (μ.pr_mono ?_).trans (μ.pr_gt_le z0 (by positivity))
    intro ω h
    unfold E at h
    unfold Z
    by_cases main : a ω ≤ D * (H * 2) * r
    · have rem : r/2 < b ω := lt_of_not_ge (fun good => h ⟨main,good⟩)
      linarith only [a0 ω, mul_lt_mul_of_pos_left rem (by positivity : 0 < 4*D*H)]
    · linarith only [main, mul_nonneg (by positivity : 0 ≤ 4*D*H) (b0 ω)]
  rw [Law.pr_not, le_div_iff₀ (by positivity)] at fail
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < D*r)
  linarith only [ez, mul_le_mul_of_nonneg_left fail (by positivity : 0 ≤ 2*H)]

/-- Apply the moment calculation on a single sample space. In the application,
a,b are the ranks of the two pieces, S is the Jacobian rank and T the defect. -/
theorem simultaneous {d : ℕ} [NeZero d] {η r : ℝ} (r0 : 0 ≤ r) (η0 : 0 ≤ η)
    (small : 2 * d * η ≤ 1) (scale : 4 * 2 ^ d * (d * η) = 1)
    (φ : ℕ → ℝ) (ρ : Fin d → ℝ) (start : φ d = r)
    (step : ∀ i : Fin d, ρ i ≤ φ (i.val + 1) ∧ φ i.val ≤ (1 + η) * φ (i.val + 1))
    (a b S T : Ω → ℝ) (a0 : ∀ ω, 0 ≤ a ω) (b0 : ∀ ω, 0 ≤ b ω)
    (tri : ∑ i, ρ i ≤ μ.ex S)
    (key : (2 ^ d - 1) * (μ.ex S - ∑ i, ρ i) + μ.ex T ≤ 2 ^ d * η * ∑ i, ρ i)
    (main : ∀ ω ∈ μ.support, a ω ≤ (2 ^ d - 1) * S ω)
    (rem : ∀ ω ∈ μ.support, b ω ≤ T ω) :
    1 / (2 * 2 ^ d)^2 ≤ μ.pr fun ω => a ω ≤ d * 2 ^ (d + 1) * r ∧ b ω ≤ r / 2 := by
  have D1 : (1 : ℝ) ≤ d := mod_cast Nat.pos_of_neZero d
  have H1 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ one_le_two
  have total := sum_ranks r0 η0 small scale φ ρ start step
  have bound : μ.ex a ≤ (2 ^ d - 1) * μ.ex S :=
    (μ.ex_mono_support main).trans_eq (μ.ex_const_mul ..)
  have budget := moment D1 H1 scale total tri key bound (μ.ex_mono_support rem)
  rw [pow_succ (2 : ℝ) d]
  exact common μ D1 H1 r0 a0 b0 budget

#print axioms growth_bound
#print axioms simultaneous
#print axioms sum_ranks
#print axioms moment
#print axioms common

end JointHalving
