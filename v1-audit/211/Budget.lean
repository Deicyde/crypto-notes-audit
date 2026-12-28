/-- A coefficient for paying for one round out of the decrease in analytic rank. -/
noncomputable def audit_scale (d : ℕ) : ℝ := 4 / 3 * d * (2 ^ d - 1)

theorem audit_scale_one : 1 ≤ audit_scale d := by
  have a : (1 : ℝ) ≤ d := mod_cast Nat.pos_of_neZero d
  have b : (2 : ℝ) ≤ 2 ^ d := le_self_pow₀ one_le_two (NeZero.ne d)
  unfold audit_scale
  exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)

/-- Paying for larger rank with the same point deficit used in the joint entropy inequality. -/
theorem audit_account {r ρ s t e : ℝ} (gap : 0 ≤ e) (tri : ρ ≤ s)
    (load : ρ ≤ d * (r + e))
    (pool : (2 ^ d - 1) * (s - ρ) + e + t ≤ 2 ^ d * tolerance d * ρ) :
    (2 ^ d - 1) * s + audit_scale d * t ≤ audit_scale d * r ∧ t ≤ r / 4 := by
  have a : (0 : ℝ) ≤ 2 ^ d - 1 := sub_nonneg.mpr (one_le_pow₀ one_le_two)
  have c : 1 ≤ audit_scale d := audit_scale_one
  have q := mul_nonneg a (sub_nonneg.mpr tri)
  have rest : (2 ^ d - 1) * (s - ρ) + t + 3 / 4 * e ≤ r / 4 := by
    have share : (2 : ℝ) ^ d * tolerance d * ρ ≤ (r + e) / 4 :=
      calc
        _ ≤ 2 ^ d * tolerance d * (d * (r + e)) :=
          mul_le_mul_of_nonneg_left load (mul_nonneg (by positivity) tolerance_nonneg)
        _ = _ := by linear_combination (r + e) / 4 * tolerance_mul (d := d)
    linarith
  refine ⟨?_, by linarith⟩
  have paid := mul_le_mul_of_nonneg_left rest (zero_le_one.trans c)
  have saved := le_mul_of_one_le_left q c
  unfold audit_scale at paid saved ⊢
  linarith only [paid, saved, mul_le_mul_of_nonneg_left load a]

/-- This step accepts an arbitrary law satisfying the aggregate condition. -/
theorem Tensor.audit_expected (F : Tensor K d σ) (μ : Law (Sample K d σ)) (family : IsFamily F (tolerance d) μ) :
    (2 ^ d - 1) * (μ.ex fun ω => (jacobian (F.enlarged ω.u) (uncurry ω.p)).rank) +
      audit_scale d * (μ.ex fun ω => defect (Fin d) (F.enlarged ω.u) (uncurry ω.p)) ≤ audit_scale d * Map.arank F ∧
    (μ.ex fun ω => defect (Fin d) (F.enlarged ω.u) (uncurry ω.p)) ≤ Map.arank F / 4 := by
  let r := Map.arank F
  let ρ := ∑ i, F.stepRank μ i
  let e := ∑ i, F.audit_gap μ i
  let s := μ.ex fun ω => (jacobian (F.enlarged ω.u) (uncurry ω.p)).rank
  have load : ρ ≤ d * (r + e) := by
    simpa [ρ, r, e, mul_add] using Finset.sum_le_sum (s := .univ) fun i _ => family.audit_charge i
  have gap : 0 ≤ e := Finset.sum_nonneg fun j _ => family.audit_gap_nonneg j
  have tri : ρ ≤ s := (μ.ex_sum ..).ge.trans (μ.ex_mono fun ω => mod_cast F.sum_rank_system_le ω.u ω.p)
  exact audit_account gap tri load family.audit_pool

theorem Tensor.audit_peel (F : Tensor K d σ) (μ : Law (Sample K d σ)) (family : IsFamily F (tolerance d) μ) :
    ∃ ν : Law (Map.Splitting F),
      (ν.ex fun D => Map.prank D.main + audit_scale d * Map.arank D.rem) ≤ audit_scale d * Map.arank F ∧
      (ν.ex fun D => Map.arank D.rem) ≤ Map.arank F / 4 := by
  choose! D main rem using fun ω (hω : ω ∈ μ.support) => F.exists_splitting fun _ => family.stages_point hω
  let s := μ.ex fun ω => (jacobian (F.enlarged ω.u) (uncurry ω.p)).rank
  let t := μ.ex fun ω => defect (Fin d) (F.enlarged ω.u) (uncurry ω.p)
  have main_cost : (μ.ex fun ω => Map.prank (D ω).main) ≤ (2 ^ d - 1) * s :=
    (μ.ex_mono_support main).trans_eq (μ.ex_const_mul ..)
  have rem_cost : (μ.ex fun ω => Map.arank (D ω).rem) ≤ t := μ.ex_mono_support rem
  have bill := F.audit_expected μ family
  refine ⟨μ.map D, ?_, rem_cost.trans bill.2⟩
  rw [Law.ex_map, Law.ex_add, Law.ex_const_mul]
  exact (add_le_add main_cost (mul_le_mul_of_nonneg_left rem_cost (zero_le_one.trans audit_scale_one))).trans bill.1

theorem audit_peel {V : Fin d → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Finite (V i)]
    {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
    (large : 4 ^ (d + 1) ^ 2 ≤ card K) (F : MultilinearMap K V W) :
    ∃ μ : Law (Map.Splitting F),
      (μ.ex fun D => Map.prank D.main + audit_scale d * Map.arank D.rem) ≤ audit_scale d * Map.arank F ∧
      (μ.ex fun D => Map.arank D.rem) ≤ Map.arank F / 4 := by
  obtain ⟨n, G, padded, recovered⟩ := Map.exists_tensor F
  obtain ⟨ν, family⟩ := exists_isFamily G large
  obtain ⟨μ, joint, rem⟩ := G.audit_peel ν family
  choose D main_le rem_le using recovered.exists_splitting
  rw [recovered.arank_le.antisymm padded.arank_le]
  refine ⟨μ.map D, ?_, (μ.ex_mono rem_le).trans rem⟩
  exact (μ.ex_mono fun a => add_le_add (Nat.cast_le.2 (main_le a))
    (mul_le_mul_of_nonneg_left (rem_le a) (zero_le_one.trans audit_scale_one))).trans joint
