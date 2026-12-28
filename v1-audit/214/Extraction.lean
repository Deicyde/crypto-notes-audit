import Combined

/- The converse of List123.hasMonomialDividing_of_kept for every polynomial numerator. -/
open Finset MvPolynomial Sum
namespace List123
variable {K ι σ : Type*} [Field K] [Fintype ι] [DecidableEq ι] [Fintype σ]
  [DecidableEq σ] [Arrangement K σ (σ ⊕ ι)] {A : Matrix ι σ K}

theorem shift_discarded {g : RatFun σ K} (hg : g ∈ discarded σ K) (t : σ → ℕ) :
    power (Sum.elim (fun i => (t i : ℤ)) 0 : σ ⊕ ι → ℤ) * g ∈ discarded σ K := by
  simp only [power, Fintype.prod_sum_type, elim_inl, elim_inr, Pi.zero_apply,
    zpow_zero, prod_const_one, mul_one, zpow_natCast]
  induction (univ : Finset σ) using Finset.induction_on with
  | empty => simpa
  | insert i s hi ih =>
    rw [prod_insert hi, mul_assoc]
    suffices ∀ n : ℕ, form (inl i : σ ⊕ ι) ^ n * ((∏ j ∈ s, form (inl j : σ ⊕ ι) ^ t j) * g)
        ∈ discarded σ K from this (t i)
    intro n
    induction n with
    | zero => simpa using ih
    | succ n hn =>
      rw [pow_succ', mul_assoc]
      exact form_mul_mem_discarded _ hn

variable (hf : f = Sum.elim (fun i : σ => Pi.single i (1 : K)) fun j => A j)
include hf

theorem extraction_iff [CharZero K] (p : MvPolynomial σ K) (c : σ → ℕ) :
    ofPoly p * power (Sum.elim (fun i => -c i - 1) 0 : σ ⊕ ι → ℤ) ∉ discarded σ K ↔
      HasMonomialDividing p c := by
  refine ⟨hasMonomialDividing_of_kept hf, ?_⟩
  rintro ⟨a, ha, hac⟩ killed
  let S := p.support.filter fun d => ∀ i, d i ≤ c i
  obtain ⟨d, hd, hmin⟩ := S.exists_minimal ⟨a, mem_filter.2 ⟨mem_support_iff.2 ha, hac⟩⟩
  obtain ⟨hdp, hdc⟩ := mem_filter.1 hd
  let u : σ ⊕ ι → ℤ := Sum.elim (fun i => -d i - 1) 0
  have cut : ofPoly p * power u ∈ discarded σ K := by
    have h := shift_discarded (ι := ι) killed (fun i => c i - d i)
    rw [mul_left_comm, ← power_add] at h
    have eq : (Sum.elim (fun i => (↑(c i - d i) : ℤ)) 0 : σ ⊕ ι → ℤ) +
        (Sum.elim (fun i => -(c i : ℤ) - 1) 0 : σ ⊕ ι → ℤ) = u := by
      funext x
      cases x with
      | inl i => simp [u, Nat.cast_sub (hdc i)] <;> ring
      | inr j => simp [u]
    rwa [eq] at h
  let q := p - monomial d (p.coeff d)
  have missing : ¬ HasMonomialDividing q (fun i => d i) := by
    rintro ⟨e, he, hed⟩
    have hne : e ≠ d := by intro heq; subst e; simp [q] at he
    have hep : e ∈ p.support := mem_support_iff.2 (by simpa [q, coeff_monomial, Ne.symm hne, hne] using he)
    have hes : e ∈ S := mem_filter.2 ⟨hep, fun i => le_trans (hed i) (hdc i)⟩
    have hle : e ≤ d := hed
    exact hne (le_antisymm hle (hmin hes hle))
  have rest : ofPoly q * power u ∈ discarded σ K := by
    by_contra h
    exact missing (hasMonomialDividing_of_kept hf h)
  have isolated := (discarded σ K).sub_mem cut rest
  simp only [q, map_sub, sub_mul, sub_sub_cancel] at isolated
  have mono : ofPoly (monomial d (p.coeff d)) = p.coeff d • power (Sum.elim (fun i => d i) 0 : σ ⊕ ι → ℤ) := by
    simp [monomial_eq, C_mul', Finsupp.prod_fintype, power, form, hf]
  have key : power ((Sum.elim (fun i => d i) 0 : σ ⊕ ι → ℤ) + u) =
      frac 0 (variableBasis : Finset (σ ⊕ ι)) := by
    rw [frac_eq_power]
    apply congrArg power
    funext e
    cases e <;> simp [u, variableBasis] <;> ring
  rw [mono, Algebra.smul_mul_assoc, ← power_add, key] at isolated
  have h := Submodule.smul_of_tower_mem (discarded σ K) (p.coeff d)⁻¹ isolated
  rw [inv_smul_smul₀ (mem_support_iff.1 hdp)] at h
  obtain ⟨D, hD, hzero⟩ := mem_discarded.1 h
  exact (isBasis_variableBasis hf).smul_frac_ne_zero hD hzero

theorem target_iff [CharZero K] (b : ι → ℕ) (c : σ → ℕ) (hb : ∀ j, 1 ≤ b j)
    (B : Finset (σ ⊕ ι)) :
    frac (target b c) B ∉ discarded σ K ↔
      HasMonomialDividing ((∏ i ∈ B.toLeftᶜ, X i) *
        ∏ j, rowForm A j ^ (if j ∈ B.toRight then b j - 1 else b j)) c := by
  rw [frac_target hf hb, extraction_iff hf]

#print axioms shift_discarded
#print axioms extraction_iff
#print axioms target_iff
#print axioms refined_splitting
end List123
