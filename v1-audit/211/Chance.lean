
/-- The two bounds hold simultaneously on more than a 1 / 2^(d+1) fraction
of the draws. This refers to the Taylor budgets themselves. -/
theorem audit_frequency {Ω : Type} (μ : Law Ω) (X Y : Ω → ℝ) (r : ℝ)
    (d : ℕ) [NeZero d] (hr : 0 ≤ r)
    (nonneg : ∀ ω ∈ μ.support, 0 ≤ X ω ∧ 0 ≤ Y ω)
    (cost : μ.ex X + audit_scale d * μ.ex Y ≤ audit_scale d * r)
    (decay : μ.ex Y ≤ r / 4) :
    1 < 2 ^ (d + 1) * μ.pr (fun ω => X ω ≤ d * 2 ^ (d + 1) * r ∧ Y ω ≤ r / 2) := by
  classical
  let A := (d : ℝ) * 2 ^ (d + 1)
  have ha : 0 < A := by
    have hd : 0 < d := Nat.pos_of_neZero d
    unfold A; positivity
  let good := fun ω => X ω ≤ A * r ∧ Y ω ≤ r / 2
  change 1 < 2 ^ (d + 1) * μ.pr good
  by_cases every : ∀ ω ∈ μ.support, good ω
  · rw [Law.pr_eq_one_iff.mpr every, mul_one]
    exact one_lt_pow₀ one_lt_two (by omega)
  push Not at every
  let fee := fun ω => A * r * (if ¬good ω then 1 else 0)
  let total := fun ω => X ω + 2 * A * Y ω
  have strict (ω) (hω : ω ∈ μ.support) (fail : ¬good ω) : fee ω < total ω := by
    simp only [fee, if_pos fail, mul_one, total]
    obtain ⟨x,y⟩ := nonneg ω hω
    by_cases first : X ω ≤ A * r
    · have second : r / 2 < Y ω := lt_of_not_ge fun h => fail ⟨first,h⟩
      linarith [mul_lt_mul_of_pos_left second ha]
    · linarith [mul_nonneg ha.le y]
  have lower (ω) (hω : ω ∈ μ.support) : fee ω ≤ total ω := by
    by_cases ok : good ω
    · obtain ⟨x,y⟩ := nonneg ω hω
      simp only [fee, if_neg (not_not.mpr ok), mul_zero, total]
      positivity
    · exact (strict ω hω ok).le
  obtain ⟨w, hw, fail⟩ := every
  have avg := μ.ex_lt_ex lower ⟨w,hw,strict w hw fail⟩
  have ind : (μ.ex fun ω => if ¬good ω then (1 : ℝ) else 0) = 1 - μ.pr good :=
    (μ.pr_eq (fun ω => ¬good ω)).symm.trans (μ.pr_not good)
  simp only [fee, total, Law.ex_add, Law.ex_const_mul, ind] at avg
  have extra : 0 ≤ 2 * A - audit_scale d := by
    unfold A audit_scale
    rw [pow_succ]
    linarith [show (0 : ℝ) ≤ d * (2 : ℝ) ^ d by positivity, Nat.cast_nonneg (α := ℝ) d]
  by_contra! low
  have q := mul_nonneg (sub_nonneg.mpr low) (mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hr)
  have paid := mul_le_mul_of_nonneg_left decay extra
  unfold A at avg paid
  unfold audit_scale at cost paid
  rw [pow_succ] at avg paid q
  linarith only [q, avg, cost, paid]

theorem Tensor.audit_simultaneous (F : Tensor K d σ) (μ : Law (Sample K d σ))
    (family : IsFamily F (tolerance d) μ) :
    1 < 2 ^ (d + 1) * μ.pr (fun ω =>
      (2 ^ d - 1 : ℝ) * (jacobian (F.enlarged ω.u) (uncurry ω.p)).rank ≤ d * 2 ^ (d + 1) * Map.arank F ∧
      defect (Fin d) (F.enlarged ω.u) (uncurry ω.p) ≤ Map.arank F / 2) := by
  have bill := F.audit_expected μ family
  refine audit_frequency μ (fun ω => (2 ^ d - 1 : ℝ) * (jacobian (F.enlarged ω.u) (uncurry ω.p)).rank)
    (fun ω => defect (Fin d) (F.enlarged ω.u) (uncurry ω.p)) _ d (Map.arank_nonneg F) ?_ ?_ bill.2
  · intro ω hω
    obtain ⟨D, _, rem⟩ := F.exists_splitting fun _ => family.stages_point hω
    exact ⟨mul_nonneg (sub_nonneg.mpr (one_le_pow₀ one_le_two)) (Nat.cast_nonneg _),
      (Map.arank_nonneg _).trans rem⟩
  · rw [Law.ex_const_mul]
    exact bill.1
