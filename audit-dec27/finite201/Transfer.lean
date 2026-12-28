import FiniteLP

/-! Finite maxima, and the actual out-of-range conclusion of Erasure.
    The pinned analytic results are the subjects of equivalences, never assumed for attainment. -/

open Finset Polynomial Real Filter Topology
namespace DelsarteLimit.FiniteReview

noncomputable section

variable {N : ℕ}

def factor (n w : ℕ) : ℝ[X] := (1 + X) ^ (n - w) * (1 - X) ^ w

def row (n : ℕ) (A : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ w ∈ range (n + 1), A w * (factor n w).coeff j

theorem columnSum {w : ℕ} (hw : w ≤ N) :
    ∑ j ∈ range (N + 1), (factor N w).coeff j = if w = 0 then 2 ^ N else 0 := by
  have hd : (factor N w).natDegree ≤ N := by
    unfold factor
    compute_degree
    omega
  have ev := Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd) (1 : ℝ)
  simp only [one_pow, mul_one] at ev
  rw [← ev]
  by_cases hz : w = 0
  · subst w
    simp [factor, one_add_one_eq_two]
  · simp [factor, hz, zero_pow hz]

theorem totalRows {A : ℕ → ℝ} (h : A 0 = 1) :
    ∑ j ∈ range (N + 1), row N A j = 2 ^ N := by
  unfold row
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_eq_single_of_mem 0 (by simp)]
  · rw [columnSum (Nat.zero_le N), h]
    simp
  · intro w hw hne
    rw [columnSum (Nat.lt_succ_iff.mp (mem_range.mp hw))]
    simp [hne]

theorem one_le_size {A : ℕ → ℝ} (hz : A 0 = 1) (hn : ∀ w ≤ N, 0 ≤ A w) :
    1 ≤ size N A := by
  calc
    1 = A 0 := hz.symm
    _ ≤ size N A := Finset.single_le_sum (f := A)
      (fun w hw => hn w (Nat.lt_succ_iff.mp (mem_range.mp hw))) (by simp)

theorem row_nonneg {A : ℕ → ℝ} (hz : A 0 = 1) (hn : ∀ w ≤ N, 0 ≤ A w) (j : ℕ) :
    0 ≤ dual N A j ↔ 0 ≤ row N A j := by
  have hs : 0 < size N A := lt_of_lt_of_le zero_lt_one (one_le_size hz hn)
  change 0 ≤ row N A j / size N A ↔ _
  constructor
  · intro h
    have hm := mul_nonneg h hs.le
    rwa [div_mul_cancel₀ _ hs.ne'] at hm
  · exact fun h => div_nonneg h hs.le

theorem size_bounds {δ : ℝ} {a : VectorAt N} (ha : Allowed δ a) :
    1 ≤ size N (extend a) ∧ size N (extend a) ≤ 2 ^ N := by
  obtain ⟨hz, hn, hd, _⟩ := ha
  refine ⟨one_le_size hz hn, ?_⟩
  have hj : ∀ j ∈ range (N + 1), 0 ≤ row N (extend a) j :=
    fun j h => (row_nonneg hz hn j).mp (hd j (Nat.lt_succ_iff.mp (mem_range.mp h)))
  have h := Finset.single_le_sum hj (show 0 ∈ range (N + 1) by simp)
  rw [totalRows hz] at h
  simpa [row, factor, size, coeff_zero_eq_eval_zero] using h

theorem read_cont (n w : ℕ) : Continuous (fun a : VectorAt n => extend a w) := by
  by_cases h : w ≤ n
  · simp only [extend, dite_eq_left h]
    exact continuous_apply _
  · simp only [extend, dite_eq_right h]
    exact continuous_const

def region (n : ℕ) (δ : ℝ) : Set (VectorAt n) :=
  {a | extend a 0 = 1} ∩ ((⋂ w : ℕ, ⋂ _ : w ≤ n, {a | 0 ≤ extend a w}) ∩
    ((⋂ j : ℕ, ⋂ _ : j ≤ n, {a | 0 ≤ row n (extend a) j}) ∩
       (⋂ w : ℕ, ⋂ _ : w ≤ n, ⋂ _ : 0 < w, ⋂ _ : (w : ℝ) < δ * n, {a | extend a w = 0})))

theorem linear_region (n : ℕ) (δ : ℝ) : {a : VectorAt n | Allowed δ a} = region n δ := by
  ext a
  simp only [region, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Allowed]
  constructor
  · rintro ⟨hz, hn, hd, hw⟩
    exact ⟨hz, hn, fun j hj => (row_nonneg hz hn j).mp (hd j hj), hw⟩
  · rintro ⟨hz, hn, hd, hw⟩
    exact ⟨hz, hn, fun j hj => (row_nonneg hz hn j).mpr (hd j hj), hw⟩

theorem allowed_compact (n : ℕ) (δ : ℝ) : IsCompact {a : VectorAt n | Allowed δ a} := by
  refine (isCompact_Icc (a := (0 : VectorAt n)) (b := fun _ => (2 : ℝ) ^ n)).of_isClosed_subset ?_ ?_
  · rw [linear_region]
    refine (isClosed_eq (read_cont n 0) continuous_const).inter (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
    · exact isClosed_iInter fun w => isClosed_iInter fun _ => isClosed_le continuous_const (read_cont n w)
    · refine isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_le continuous_const ?_
      unfold row
      exact continuous_finsetSum _ fun w _ => (read_cont n w).mul continuous_const
    · exact isClosed_iInter fun w => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_iInter fun _ => isClosed_eq (read_cont n w) continuous_const
  · intro a ha
    change Allowed δ a at ha
    have he : ∀ i : Fin (n + 1), extend a i.val = a i := by
      intro i
      simp [extend, Nat.le_of_lt_succ i.isLt]
    constructor
    · intro i
      change (0 : ℝ) ≤ a i
      rw [← he i]
      exact ha.2.1 _ (Nat.le_of_lt_succ i.isLt)
    · intro i
      change a i ≤ (2 : ℝ) ^ n
      rw [← he i]
      exact le_trans (Finset.single_le_sum (f := extend a)
        (fun w hw => ha.2.1 w (Nat.lt_succ_iff.mp (mem_range.mp hw))) (mem_range.mpr i.isLt))
        (size_bounds ha).2

theorem allowed_nonempty (n : ℕ) (δ : ℝ) : Set.Nonempty {a : VectorAt n | Allowed δ a} := by
  let a : VectorAt n := fun i => if i.val = 0 then 1 else 0
  have hh : ∀ w : ℕ, extend a w = if w = 0 then 1 else 0 := by
    intro w
    by_cases hw : w ≤ n
    · simp [extend, hw, a]
    · have hz : w ≠ 0 := by omega
      simp [extend, hw, hz]
  rw [linear_region]
  refine ⟨a, ?_⟩
  simp only [region, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  refine ⟨by simp [hh], ?_, ?_, ?_⟩
  · intro w _
    rw [hh]
    split <;> simp
  · intro j _
    unfold row
    rw [Finset.sum_eq_single_of_mem 0 (by simp)]
    · simp [hh, factor, Polynomial.coeff_one_add_X_pow]
    · intro w _ hne
      simp [hh, hne]
  · intro w _ hw _
    simp [hh, hw.ne']

theorem maximum (n : ℕ) (δ : ℝ) : IsGreatest (attainable n δ) (LP n δ) := by
  have hc : IsCompact (attainable n δ) := by
    apply (allowed_compact n δ).image
    unfold size
    exact continuous_finsetSum _ fun w _ => read_cont n w
  obtain ⟨m, hm⟩ := hc.exists_isGreatest ((allowed_nonempty n δ).image _)
  rw [LP, ← exact_objectives, hm.csSup_eq]
  exact hm

theorem limit_max_iff :
    Limit ↔ ∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ M : ℕ → ℝ,
      (∀ n, IsGreatest (attainable n δ) (M n)) ∧
      Tendsto (fun n : ℕ => logb 2 (M n) / n) atTop (𝓝 (curve δ)) := by
  constructor
  · exact fun h δ hδ => ⟨fun n => LP n δ, fun n => maximum n δ, h δ hδ⟩
  · intro h δ hδ
    obtain ⟨M, hm, ht⟩ := h δ hδ
    have he : M = fun n => LP n δ := funext fun n => (hm n).unique (maximum n δ)
    rwa [he] at ht

theorem gap_log_iff :
    Gap ↔ ∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ c > (0 : ℝ),
      ∀ᶠ n : ℕ in atTop, ∀ code : Finset (Fin n → Bool), code.Nonempty →
        Code.DistanceAtLeast (code : Set (Fin n → Bool)) (δ * n) →
        logb 2 code.card / n ≤ curve δ - c := by
  constructor
  · intro h δ hδ
    obtain ⟨c, hc, he⟩ := h δ hδ
    refine ⟨c, hc, ?_⟩
    filter_upwards [he, eventually_gt_atTop 0] with n hn hpos code hne hd
    have hcard : (0 : ℝ) < code.card := by exact_mod_cast Finset.card_pos.mpr hne
    exact (div_le_iff₀ (by positivity)).mpr ((logb_le_iff_le_rpow one_lt_two hcard).mpr (hn code hd))
  · intro h δ hδ
    obtain ⟨c, hc, he⟩ := h δ hδ
    refine ⟨c, hc, ?_⟩
    filter_upwards [he, eventually_gt_atTop 0] with n hn hpos code hd
    by_cases hne : code.Nonempty
    · have hcard : (0 : ℝ) < code.card := by exact_mod_cast Finset.card_pos.mpr hne
      exact (logb_le_iff_le_rpow one_lt_two hcard).mp ((div_le_iff₀ (by positivity)).mp (hn code hne hd))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      positivity

def CloseAt (n : ℕ) (A : ℕ → ℝ) (c : ℝ) (w : ℕ) : Prop :=
  |A w - binomialEntry n A w| ≤ exp (-c * n) * binomialEntry n A w

theorem close_outside {w : ℕ} (hw : N < w) (A : ℕ → ℝ) (c : ℝ) :
    CloseAt N A c w ↔ A w = 0 := by
  simp [CloseAt, binomialEntry, Nat.choose_eq_zero_of_lt hw]

theorem erased_is_extension {d c : ℝ} {A : ℕ → ℝ} (hd : HasDistance A d)
    (hb : ∀ w : ℕ, d ≤ w → CloseAt N A c w) :
    extend (cut N A) = A := by
  funext w
  by_cases hw : w ≤ N
  · exact agree A hw
  · have hout := lt_of_not_ge hw
    have hz : A w = 0 := by
      rcases lt_or_ge (w : ℝ) d with h | h
      · exact hd w (Nat.zero_lt_of_lt hout) h
      · exact (close_outside hout A c).mp (hb w h)
    simp [extend, hw, hz]

theorem erasure_finite_iff :
    Erasure ↔ ∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ R ∈ Set.Ioo 0 (curve δ), ∃ c > (0 : ℝ),
      ∀ᶠ n : ℕ in atTop, ∃ a : VectorAt n,
        Allowed δ a ∧ size n (extend a) = 2 ^ (R * n) ∧
          ∀ w ≤ n, δ * n ≤ w → CloseAt n (extend a) c w := by
  constructor
  · intro h δ hδ R hR
    obtain ⟨c, hc, he⟩ := h δ hδ R hR
    refine ⟨c, hc, ?_⟩
    filter_upwards [he] with n hn
    obtain ⟨A, hf, hd, hs, hb⟩ := hn
    have hA := erased_is_extension (N := n) (c := c) hd hb
    refine ⟨cut n A, ?_⟩
    rw [exact_extension, hA]
    exact ⟨⟨hf, hd⟩, hs, fun w _ hw => hb w hw⟩
  · intro h δ hδ R hR
    obtain ⟨c, hc, he⟩ := h δ hδ R hR
    refine ⟨c, hc, ?_⟩
    filter_upwards [he] with n hn
    obtain ⟨a, ha, hs, hb⟩ := hn
    obtain ⟨hf, hd⟩ := (exact_extension δ a).mp ha
    refine ⟨extend a, hf, hd, hs, ?_⟩
    intro w hw
    by_cases hle : w ≤ n
    · exact hb w hle hw
    · exact (close_outside (lt_of_not_ge hle) (extend a) c).mpr (by simp [extend, hle])

/-- Specialize the formal erasure guarantee at both of the printed distances.
    The two exact sizes give the stated asymptotic sizes with zero relative error. -/
theorem paper_lower_exact (hb : Branches) (hc : CurveShape) (he : Erasure)
    {k η : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) 1) (hη : η ∈ Set.Ioo 0 (alpha k)) :
    ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (rate k * n) ∈ attainable n (beta k - η) ∧
      (2 : ℝ) ^ ((1 - rate k) * n) ∈ attainable n (alpha k - η) := by
  have hk' : k ∈ Set.Ioc (0 : ℝ) 1 := ⟨hk.1, hk.2.le⟩
  have ha := Set.mem_image_of_mem alpha hk'
  have hb' := Set.mem_image_of_mem beta hk'
  have hr := Set.mem_image_of_mem rate hk'
  rw [hb.2.1] at ha
  rw [hb.2.2.2.1] at hb'
  rw [hb.2.2.2.2.2] at hr
  have hab : alpha k ≤ beta k := ha.2.trans hb'.1
  have ha' : alpha k ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨ha.1, hab.trans_lt hb'.2⟩
  have hb'' : beta k ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨ha.1.trans_le hab, hb'.2⟩
  have step (x R : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hηx : η < x)
      (hp : 0 < R) (hrx : curve x = R) :
      ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (R * n) ∈ attainable n (x - η) := by
    have hlt := sub_lt_self x hη.1
    have hx' : x - η ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨sub_pos.mpr hηx, hlt.trans hx.2⟩
    have hR : R < curve (x - η) := hrx ▸ hc.2.2.2.1 hx' hx hlt
    obtain ⟨_, _, h⟩ := erasure_finite_iff.mp he (x - η) hx' R ⟨hp, hR⟩
    filter_upwards [h] with n hn
    obtain ⟨a, ha₀, hs, _⟩ := hn
    exact ⟨a, ha₀, hs⟩
  have hpos : 0 < 1 - rate k := sub_pos.mpr (hr.2.trans_lt (by norm_num))
  exact (step _ _ hb'' (hη.2.trans_le hab) hr.1 (hc.2.1 k hk').1).and
    (step _ _ ha' hη.2 hpos (hc.2.1 k hk').2)

#print axioms size_bounds
#print axioms allowed_compact
#print axioms allowed_nonempty
#print axioms maximum
#print axioms limit_max_iff
#print axioms gap_log_iff
#print axioms erased_is_extension
#print axioms erasure_finite_iff
#print axioms paper_lower_exact
end
end DelsarteLimit.FiniteReview
