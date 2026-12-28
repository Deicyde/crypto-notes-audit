theorem conditional_tangent {Ω : Type} {ν : Law Ω} {G : Ω → Prop} {Y Z : Ω → ℝ} {c q a : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hY : ∀ ω, 0 ≤ Y ω) (hZ : ∀ ω, 0 ≤ Z ω) (likely : q ≤ ν.pr G)
    (large : ∀ ω, G ω → c * exp (-Y ω) ≤ Z ω) : c * exp (-a) * (q * (a + 1) - ν.ex Y) ≤ ν.ex Z := by
  classical
  calc c * exp (-a) * (q * (a + 1) - ν.ex Y) ≤ c * exp (-a) * (ν.pr G * (a + 1) - ν.ex Y) := by gcongr
    _ = ν.ex fun ω => c * exp (-a) * ((if G ω then 1 else 0) * (a + 1) - Y ω) := by
        rw [Law.ex_const_mul, Law.ex_sub, Law.ex_mul_const, Law.pr_eq]
    _ ≤ ν.ex Z := Law.ex_mono_support _ fun ω hω => ?_
  split_ifs with h
  · calc _ ≤ c * exp (-a) * exp (a - Y ω) := by gcongr; linarith [add_one_le_exp (a - Y ω)]
      _ = c * exp (-Y ω) := by rw [mul_assoc, ← exp_add]; congr 2; ring
      _ ≤ Z ω := large ω h
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hY ω])).trans (hZ ω)

open Filter Topology

theorem average_true {Y Z : (ι → ℕ) → ℝ} {c a q R : ℝ} (hc : 0 ≤ c)
    (point : ∀ x, c * exp (-a) * (q * (a + 1) - Y x) ≤ Z x)
    (budget : ∀ s : Finset (ι → ℕ), ∑ x ∈ s, geometric x * Y x ≤ q * a)
    (output : ∀ s : Finset (ι → ℕ), ∑ x ∈ s, geometric x * Z x ≤ R) :
    c * exp (-a) * q ≤ R := by
  have mass : Tendsto (fun s : Finset (ι → ℕ) => ∑ x ∈ s, geometric x) atTop (𝓝 1) := geometric_sum
  have limit := (tendsto_const_nhds (x := c * exp (-a))).mul ((mass.mul_const (q * (a+1))).sub_const (q*a))
  suffices c * exp (-a) * (1 * (q * (a + 1)) - q * a) ≤ R by
    rwa [show 1 * (q * (a + 1)) - q * a = q by ring] at this
  refine le_of_tendsto limit (Eventually.of_forall fun s => ?_)
  calc c * exp (-a) * ((∑ x ∈ s, geometric x) * (q * (a+1)) - q*a) ≤
      c * exp (-a) * ((∑ x ∈ s, geometric x) * (q * (a+1)) - ∑ x ∈ s, geometric x * Y x) := by
        gcongr
        exact budget s
    _ = ∑ x ∈ s, geometric x * (c * exp (-a) * (q * (a + 1) - Y x)) := by
        rw [sum_mul, ← sum_sub_distrib, mul_sum]
        exact sum_congr rfl fun x _ => by ring
    _ ≤ R := (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (point x) (geometric_nonneg x)).trans (output s)

noncomputable def spent (κ : ℕ) (P : Multilinear ι) (j : ℕ) (x : ι → ℕ) :=
  totalLoss κ (P.atRound x j) (after j x) (univ.sup x)

theorem no_loss_later (κ : ℕ) (P : Multilinear ι) (j : ℕ) (x : ι → ℕ) {b : ℕ}
    (late : univ.sup x < b) : loss κ (P.atRound x j) (after j x) b = 0 := by
  have empty : ({i | after j x i = b} : Finset ι) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    exact ((after_le j x i).trans_lt ((le_sup (mem_univ i)).trans_lt late)).ne (mem_filter.mp hi).2
  rw [loss, empty]
  have fixed (F : Finset (Set (ι → Bool))) : maxGrowth F ∅ = 1 := by
    refine le_antisymm ((fold_max_le _).2 ⟨le_rfl, fun B _ => ?_⟩) ((le_fold_max _).2 (.inl le_rfl))
    by_cases h : μ B = 0
    · simp [h]
    · simp [div_self h]
  rw [fixed, log_one]

/-- All positive partial sums of the genuine geometric expectation satisfy the budget. -/
theorem true_budget (κ : ℕ) (P : Multilinear ι) (j : ℕ) (s : Finset (ι → ℕ)) :
    ∑ x ∈ s, geometric x * spent κ P j x ≤ 0.34 * κ := by
  refine finite_transfer (m := 0) (fun x => totalLoss_nonneg _ _ _ _) (fun H _ => ?_) s
  refine le_trans ?_ (ex_totalLoss_le κ P H j)
  refine Law.ex_mono_support _ fun x hx => ?_
  have small : univ.sup x ≤ H := Finset.sup_le fun i _ => le_of_mem_support_lifetime (Law.mem_support_pi.mp hx i)
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl small)
    fun _ _ _ => log_nonneg ((le_fold_max _).2 (.inl le_rfl))

theorem true_loss (κ : ℕ) (P : Multilinear ι) (j : ℕ) :
    Summable (fun x => geometric x * spent κ P j x) ∧
    (∑' x, geometric x * spent κ P j x) ≤ 0.34 * κ := by
  have sm := summable_of_sum_le (fun x => mul_nonneg (geometric_nonneg x)
    (show 0 ≤ spent κ P j x from totalLoss_nonneg _ _ _ _)) (true_budget κ P j)
  exact ⟨sm, sm.tsum_le_of_sum_le (true_budget κ P j)⟩

/-- **Theorem 5.1.** -/
theorem paper_scales {B : Set (ι → Bool)} (hB : IsSupport d B) (h0 : origin ∈ B) (hκ : 0 < κ)
    (low : 20 * d ≤ κ * m) : 1.8 / 3 ^ κ ≤ (scaleMixture ι m).pr (· ∈ B) := by
  obtain ⟨f, hf, rfl⟩ := hB
  obtain ⟨P, degree, rfl⟩ := Multilinear.exists_eval_eq hf
  let Y (x : ι → ℕ) := (unif (Fin m)).ex fun j => spent κ P (j + 1) x
  let Z (x : ι → ℕ) := (unif (Fin m)).ex fun j => μ (support (P.atRound x (j + 1)).eval)
  calc (1.8 / 3 ^ κ : ℝ) = 2 / 2 ^ κ * (2 / 3) ^ κ * 0.9 := by rw [div_pow]; field_simp; norm_num
    _ ≤ 2 / 2 ^ κ * exp (-(κ * (0.34 / 0.9))) * 0.9 := by
        rw [← mul_neg, exp_nat_mul]
        gcongr
        numerical
    _ ≤ (scaleMixture ι m).pr fun x => P.eval x ≠ 0 := by
      refine average_true (Y := Y) (Z := Z) (by positivity) ?_ ?_ ?_
      · intro x
        refine conditional_tangent (ν := unif (Fin m))
          (Y := fun j => spent κ P (j + 1) x) (Z := fun j => μ (support (P.atRound x (j + 1)).eval))
          (by positivity) (by positivity) (fun _ => totalLoss_nonneg _ _ _ _) (fun _ => μ_nonneg _)
          (pr_isGood_ge (P.empty_mem_monomials h0) degree hκ low x) ?_
        exact fun j good => good.le_μ_support hκ fun i => (after_le _ _ i).trans (le_sup (mem_univ i))
      · intro s
        unfold Y
        simp only [← Law.ex_const_mul, ← Law.ex_sum]
        exact Law.ex_le_const _ fun j => (true_budget κ P (j+1) s).trans_eq (by ring)
      · intro s
        refine finite_transfer (m := m) (fun x => Law.ex_nonneg _ _ fun _ => μ_nonneg _) (fun H hH => ?_) s
        rw [Law.ex_comm, scaleMixture, Law.pr_bind]
        exact (Law.ex_congr (unif (Fin m)) fun (j : Fin m) =>
          ex_μ_support_atRound P (j := j.val + 1) (m := H) ((Nat.succ_le_of_lt j.isLt).trans hH)).le
