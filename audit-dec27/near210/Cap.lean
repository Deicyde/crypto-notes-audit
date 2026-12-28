import GowersFour.Statements

/-! Transfer a linear estimate at norm one and the source's capped conclusion
to a single exponent on the full interval. The analytic estimate is an input. -/
open GowersFour
namespace Near210

theorem reciprocal {t : ℝ} (ht : 0 ≤ t) (_one : t ≤ 1) (n : ℕ) :
    (1 + n * (1-t)) * t^n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, mul_comm (t^n), ← mul_assoc]
    apply le_trans _ ih
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg ht n)
    have z : 0 ≤ ((n : ℝ)+1) * (1-t)^2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    linarith

theorem scale {δ : ℝ} (hd : 0 < δ) (ho : δ ≤ 1) (C N : ℕ)
    (large : (2:ℝ)*95551504 ≤ N) (hp : 0 < N) :
    δ ^ (N * (C+1)) ≤
      if 1 - δ ≤ (1:ℝ)/N then 1 - 95551504 * (1-δ) else (min δ (1/2)) ^ C := by
  have main := reciprocal hd.le ho N
  have pos : (0:ℝ) < N := Nat.cast_pos.mpr hp
  split
  next near =>
    refine (pow_le_pow_of_le_one hd.le ho (Nat.le_mul_of_pos_right _ (Nat.succ_pos C))).trans ?_
    have up : (N:ℝ)*(1-δ) ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ pos).mp near
    have low : 0 ≤ (N:ℝ)*(1-δ) := mul_nonneg pos.le (by linarith)
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 1+N*(1-δ) by linarith)
    apply main.trans
    have a := mul_le_mul_of_nonneg_right up (show 0 ≤ 1-δ by linarith)
    have b := mul_le_mul_of_nonneg_right large (show 0 ≤ 1-δ by linarith)
    linarith
  next far =>
    rw [pow_mul]
    have bound : δ^N ≤ min δ (1/2) := by
      apply le_min
      · exact pow_le_of_le_one hd.le ho hp.ne'
      · have diff : 1 < (1-δ)*(N:ℝ) := lt_of_not_ge fun h => far ((le_div_iff₀ pos).mpr h)
        have h : (2:ℝ) ≤ 1+N*(1-δ) := by linarith
        have aux := (mul_le_mul_of_nonneg_right h (pow_nonneg hd.le N)).trans main
        linarith
    exact (pow_le_pow_of_le_one (pow_nonneg hd.le _) (bound.trans (min_le_left _ _) |>.trans ho)
      (Nat.le_succ C)).trans (pow_le_pow_left₀ (pow_nonneg hd.le _) bound _)

theorem give {δ : ℝ} (hd : 0 < δ) (ho : δ ≤ 1) (C : ℕ) :
    δ ^ ((2^36 : ℕ) * (C+1)) ≤
      if 1 - δ ≤ (1:ℝ)/2^36 then 1 - 95551504 * (1-δ) else (min δ (1/2)) ^ C := by
  have h := scale hd ho C (2^36) (by norm_num) (by decide)
  rw [Nat.cast_pow,Nat.cast_ofNat] at h
  exact h

theorem combine {α : Type} {P : α → Prop} {corr : α → ℝ} {t : ℝ} {C : ℕ}
    (capped : ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 → δ ≤ t → ∃ x, P x ∧ δ^C ≤ corr x)
    (near : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → δ ≤ t → 1-δ ≤ (1:ℝ)/2^36 →
      ∃ x, P x ∧ 1 - 95551504*(1-δ) ≤ corr x)
    {δ : ℝ} (hd : 0 < δ) (ho : δ ≤ 1) (h : δ ≤ t) :
    ∃ x, P x ∧ δ^((2^36:ℕ)*(C+1)) ≤ corr x := by
  have step := give hd ho C
  split at step
  · obtain ⟨x,hx,large⟩ := near δ hd ho h (by assumption)
    exact ⟨x,hx,step.trans large⟩
  · obtain ⟨x,hx,large⟩ := capped (min δ (1/2)) (by positivity) (min_le_right _ _)
      ((min_le_left _ _).trans h)
    exact ⟨x,hx,step.trans large⟩

theorem binary (source : InverseTheoremTwo)
    (near : ∀ (n : ℕ) (δ : ℝ) (f : (Fin n → ZMod 2) → ℂ), OneBounded f →
      0 < δ → δ ≤ 1 → δ ≤ gowersNorm 4 f → 1-δ ≤ (1:ℝ)/2^36 →
      ∃ P : (Fin n → ZMod 2) → UnitAddCircle, IsNonclassicalCubic P ∧
        1 - 95551504*(1-δ) ≤ correlation f fun x => (P x).toCircle) :
    ∃ C : ℕ, ∀ (n : ℕ) (δ : ℝ) (f : (Fin n → ZMod 2) → ℂ),
      0 < δ → δ ≤ 1 → OneBounded f → δ ≤ gowersNorm 4 f →
      ∃ P : (Fin n → ZMod 2) → UnitAddCircle, IsNonclassicalCubic P ∧
        δ ^ C ≤ correlation f fun x => (P x).toCircle := by
  obtain ⟨C,fits⟩ := source
  refine ⟨2^36*(C+1),fun n δ f hd ho hf h => ?_⟩
  apply combine (C := C) (P := fun P : (Fin n → ZMod 2) → UnitAddCircle => IsNonclassicalCubic P)
    (corr := fun P => correlation f fun x => (P x).toCircle) _ _ hd ho h
  · exact fun ε he small => fits n ε f he small hf
  · exact fun ε => near n ε f hf

theorem odd (source : InverseTheoremOdd) (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (near : ∀ (n : ℕ) (δ : ℝ) (f : (Fin n → ZMod p) → ℂ), OneBounded f →
      0 < δ → δ ≤ 1 → δ ≤ gowersNorm 4 f → 1-δ ≤ (1:ℝ)/2^36 →
      ∃ P : MvPolynomial (Fin n) (ZMod p), P.totalDegree ≤ 3 ∧
        1 - 95551504*(1-δ) ≤ correlation f fun x => ω (P.eval x)) :
    ∃ C : ℕ, ∀ (n : ℕ) (δ : ℝ) (f : (Fin n → ZMod p) → ℂ),
      0 < δ → δ ≤ 1 → OneBounded f → δ ≤ gowersNorm 4 f →
      ∃ P : MvPolynomial (Fin n) (ZMod p), P.totalDegree ≤ 3 ∧
        δ ^ C ≤ correlation f fun x => ω (P.eval x) := by
  obtain ⟨C,fits⟩ := source p hp
  refine ⟨2^36*(C+1),fun n δ f hd ho hf h => ?_⟩
  apply combine (C := C) (P := fun P : MvPolynomial (Fin n) (ZMod p) => P.totalDegree ≤ 3)
    (corr := fun P => correlation f fun x => ω (P.eval x)) _ _ hd ho h
  · exact fun ε he small => fits n ε f he small hf
  · exact fun ε => near n ε f hf

#print axioms reciprocal
#print axioms scale
#print axioms give
#print axioms combine
#print axioms binary
#print axioms odd
end Near210
