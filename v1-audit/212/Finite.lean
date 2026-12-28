namespace Froberg
open PowerSeries
variable {T : PowerSeries ℝ →ₗ[ℝ] PowerSeries ℝ} {K : PowerSeries ℝ} {c : ℝ}

-- A drop at a single degree forces a definite change somewhere in that finite prefix.
theorem finite_error (hT : IsAveraging T) (hc : 0 ≤ c) (eq : T K = c • K)
    (e : ℕ) (pos : ∀ i ≤ e, 0 < coeff i K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (P Q : PowerSeries ℝ) (δ : ℝ), 0 ≤ δ → c • Q ≼ T P →
      (∀ j ≤ e, coeff j P ≤ coeff j Q + δ) →
      ∀ r : ℝ, coeff e P ≤ r * coeff e K → ∀ i ≤ e, coeff i P ≤ (r + M * δ) * coeff i K := by
  induction e with
  | zero =>
    refine ⟨0, le_rfl, fun P Q δ _ _ _ r last i hi => ?_⟩
    simpa [Nat.le_zero.1 hi] using last
  | succ e ih =>
    obtain ⟨M,hM,prev⟩ := ih (fun i hi => pos i (by omega))
    let w := coeff e (T (z ^ (e + 1)))
    have hw : 0 < w := hT _ e (by intro i hi; simp [coeff_X_pow, show i ≠ e + 1 by omega]) (by simp [coeff_X_pow])
    have he := pos e (by omega)
    have hn := pos (e+1) le_rfl
    let L := c * (M * coeff e K + 1) / w
    have hL : 0 ≤ L := by unfold L; positivity
    have Lw : L * w = c * (M * coeff e K + 1) := div_mul_cancel₀ _ hw.ne'
    refine ⟨L / coeff (e+1) K, by positivity, fun P Q δ hδ step close r last i hi => ?_⟩
    by_cases h : i = e+1
    · subst i
      exact last.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hn.le)
    let p := coeff e P / coeff e K
    have hp : p * coeff e K = coeff e P := div_mul_cancel₀ _ he.ne'
    let q := p + M * δ
    have prior : ∀ j ≤ e, coeff j P ≤ q * coeff j K :=
      prev P Q δ hδ step (fun j hj => close j (by omega)) p hp.ge
    have nxt : q * coeff (e+1) K - L * δ ≤ coeff (e+1) P := by
      by_contra! bad
      let R := q • K - (L * δ) • (z ^ (e+1))
      have hR : coeff e (T P) < coeff e (T R) := by
        apply hT.lt
        · intro j hj
          simpa [R, coeff_X_pow, show j ≠ e+1 by omega] using prior j hj
        · simpa [R, coeff_X_pow] using bad
      have eval : coeff e (T R) = c * (coeff e P - δ) := by
        simp only [R, map_sub, map_smul, eq, coeff_smul, smul_eq_mul]
        change q * (c * coeff e K) - L * δ * w = _
        rw [show L * δ * w = (L * w) * δ by ring, Lw, ← hp]
        unfold q
        ring
      have lo : c * coeff e Q ≤ coeff e (T P) := by simpa using step e
      rw [eval] at hR
      exact (lo.trans_lt hR).not_ge (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (close e (by omega))) hc)
    have bound : q ≤ r + L / coeff (e+1) K * δ := by
      apply le_of_mul_le_mul_right _ hn
      rw [add_mul r, mul_right_comm (L / coeff (e+1) K), div_mul_cancel₀ _ hn.ne']
      exact sub_le_iff_le_add.mp (nxt.trans last)
    exact (prior i (by omega)).trans (mul_le_mul_of_nonneg_right bound (pos i hi).le)

variable {System : Type*} {H : System → PowerSeries ℝ}

-- It suffices to move down from one current system. Every nonterminal move
-- drops the sum over degrees zero through e by more than δ.
theorem finite_moves (nonneg : ∀ A, 0 ≼ H A)
    (move : ∀ A, ∃ B, H B ≼ H A ∧ c • H B ≼ T (H A))
    (e : ℕ) {δ : ℝ} (hδ : 0 < δ) (A : System) :
    ∃ B C, H B ≼ H A ∧ c • H C ≼ T (H B) ∧ ∀ i ≤ e, coeff i (H B) ≤ coeff i (H C) + δ := by
  let mass (X : System) := ∑ i ∈ Finset.range (e+1), coeff i (H X)
  obtain ⟨k,hk⟩ := exists_nat_gt (mass A / δ)
  have budget : mass A < k * δ := (div_lt_iff₀ hδ).mp hk
  clear hk
  induction k generalizing A with
  | zero =>
    have pos : 0 ≤ mass A := Finset.sum_nonneg fun i _ => nonneg_iff.mp (nonneg A) i
    simp only [Nat.cast_zero, zero_mul] at budget
    exact False.elim (budget.not_ge pos)
  | succ k ih =>
    obtain ⟨B,le,step⟩ := move A
    by_cases close : ∀ i ≤ e, coeff i (H A) ≤ coeff i (H B) + δ
    · exact ⟨A,B,.refl _,step,close⟩
    push Not at close
    obtain ⟨i,hi,drop⟩ := close
    have gap : δ < mass A - mass B := by
      unfold mass
      rw [← Finset.sum_sub_distrib]
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun j => coeff j (H A) - coeff j (H B))
        (fun j _ => sub_nonneg.mpr (le j)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
      linarith
    rw [Nat.cast_succ, add_mul, one_mul] at budget
    obtain ⟨C,D,hC,hD,h⟩ := ih B (by linarith)
    exact ⟨C,D,hC.trans le,hD,h⟩

theorem finite_comparison (nonneg : ∀ A, 0 ≼ H A) (start : ∀ A, coeff 0 K ≤ coeff 0 (H A))
    (hT : IsAveraging T) (hc : 0 ≤ c) (eq : T K = c • K)
    (move : ∀ A, ∃ B, H B ≼ H A ∧ c • H B ≼ T (H A))
    (A : System) : truncation K ≼ H A := by
  apply truncation_le (nonneg A)
  intro e pos
  obtain ⟨M,hM,estimate⟩ := finite_error hT hc eq e pos
  have he := pos e le_rfl
  have h0 := pos 0 (Nat.zero_le _)
  by_contra! bad
  let r := coeff e (H A) / coeff e K
  have hr : r < 1 := (div_lt_iff₀ he).mpr (by simpa using bad)
  let δ := (1-r) / (M+1)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hr) (by positivity)
  obtain ⟨B,C,le,step,close⟩ := finite_moves nonneg move e hδ A
  have endpt : coeff e (H B) ≤ r * coeff e K := (le e).trans_eq (div_mul_cancel₀ _ he.ne').symm
  have lo := (start B).trans (estimate (H B) (H C) δ hδ.le step close r endpt 0 (Nat.zero_le _))
  have h1 : 1 ≤ r + M * δ := le_of_mul_le_mul_right (by simpa using lo) h0
  have budget : δ * (M+1) = 1-r := div_mul_cancel₀ _ (by positivity)
  linarith

end Froberg
