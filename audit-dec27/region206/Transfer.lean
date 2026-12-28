import RealLDC.Codes.Decoders
import Region

/-! Compare Definition 1.1 to tests on a positive-measure set of messages.
The finite averaging argument follows the pinned RealLDC.Codes.Decoders,
adapted to independent real offsets, an arbitrary base point and arbitrary fills. -/

noncomputable section
namespace RealLDC.Regional

open Finset MeasureTheory Function Real
open Cryptography (QueryAlg)

variable {𝔽 : Type} [RCLike 𝔽] [MeasurableSpace 𝔽] [MeasurableAdd 𝔽]
    {k n q : ℕ} {ρ : ℝ} {C : (Fin k → 𝔽) →ₗ[𝔽] Fin n → 𝔽}
    {μ : Measure (Fin k → 𝔽)} [SFinite μ] [Measure.IsAddLeftInvariant μ]

def overwrite (C : (Fin k → 𝔽) →ₗ[𝔽] Fin n → 𝔽)
    (Z : Finset (Fin n)) (p : Fin n → 𝔽) (x : Fin k → 𝔽) (i : Fin n) : 𝔽 :=
  if i ∈ Z then p i else C x i

/-- A separate decoder, fill, message set and probability are allowed for
each requested coordinate and each allowed set of overwritten positions. -/
def Tests (q : ℕ) (ρ : ℝ) (C : (Fin k → 𝔽) →ₗ[𝔽] Fin n → 𝔽) (μ : Measure (Fin k → 𝔽)) : Prop :=
  ∀ (j : Fin k) (Z : Finset (Fin n)), #Z ≤ ρ * n →
    ∃ (A : Decoder 𝔽 n q) (p : Fin n → 𝔽) (s : Set (Fin k → 𝔽)) (ε : ℝ),
      MeasurableSet s ∧ 0 < μ s ∧ 0 < ε ∧
      ∀ x ∈ s, A.Outputs (overwrite C Z p x) (x j) ε

omit [SFinite μ] [Measure.IsAddLeftInvariant μ] [MeasurableAdd 𝔽] in
theorem from_standard (h : IsLocallyDecodable q ρ C) (hμ : μ ≠ 0) : Tests q ρ C μ := by
  obtain ⟨ε, pos, A, hA⟩ := h
  intro j Z hZ
  refine ⟨A j, 0, Set.univ, ε, MeasurableSet.univ,
    pos_iff_ne_zero.mpr (Measure.measure_univ_ne_zero.mpr hμ), pos, ?_⟩
  intro x _
  refine hA _ j _ (le_trans (Nat.cast_le.2 (card_le_card fun v hv => ?_)) hZ)
  exact by_contra fun out => (mem_filter.1 hv).2 (ite_eq_right out)

/-- A local conclusion for a single coordinate and error pattern. -/
theorem span_on_region (j : Fin k) (Z : Finset (Fin n)) (A : Decoder 𝔽 n q) (p : Fin n → 𝔽)
    {s : Set (Fin k → 𝔽)} {ε : ℝ} (hs : MeasurableSet s) (hp : 0 < μ s) (pos : 0 < ε)
    (hA : ∀ x ∈ s, A.Outputs (overwrite C Z p x) (x j) ε) :
    ∃ σ, (Disjoint σ Z ∧ #σ ≤ q) ∧ Decodes C.toMatrix'.row σ j := by
  classical
  by_contra none
  let 𝒬 := {σ : Finset (Fin n) // Disjoint σ Z ∧ #σ ≤ q}
  choose m one zero using fun σ : 𝒬 => exists_invisible fun decodes => none ⟨σ.1, σ.2, decodes⟩
  obtain ⟨t, ht⟩ := exists_nat_gt (Fintype.card 𝒬 / ε)
  let v (σ : 𝒬) : ℝ →+ (Fin k → 𝔽) :=
    { toFun := fun a => (a : 𝔽) • m σ
      map_zero' := by simp
      map_add' := by intros; simp [add_smul] }
  obtain ⟨x₀,a,inj,hit⟩ := MessageArrays.grid hs hp v t univ
  let x (ξ : 𝒬 → Fin (t + 1)) := (∑ σ, v σ (a σ (ξ σ))) + x₀
  let w (ξ : 𝒬 → Fin (t + 1)) := overwrite C Z p (x ξ)
  have vary (ξ σ b) :
      x (update ξ σ b) = ((a σ b : ℝ) : 𝔽) • m σ +
        (∑ τ ∈ univ.erase σ, v τ (a τ (ξ τ))) + x₀ := by
    simp only [x]
    rw [← add_sum_erase _ _ (mem_univ σ), update_self,
      sum_congr rfl fun τ hτ => by rw [update_of_ne (ne_of_mem_erase hτ)]]
    rfl
  have succeeds (ξ) : A.Outputs (w ξ) (x ξ j) ε := hA _ (hit ξ)
  have guess (T : QueryAlg (Fin n) 𝔽 𝔽) (σ : 𝒬) :=
    pr_reads_and_right_le T (w := w) (y := (x · j)) σ (σ := σ.1 ∪ Z)
      (fun ξ b c i hi => by
        rcases mem_union.1 hi with hi | hi
        · simp [w, overwrite, vary, zero σ i hi]
        · simp [w, overwrite, hi])
      (fun ξ b c e => inj σ (by simpa [vary, one] using e))
  have : ε ≤ Fintype.card 𝒬 * (1 / (t + 1 : ℕ)) := A.le_of_forall_tree _ succeeds fun ω => by
    refine (Law.pr_mono _ fun ξ right => ?_).trans (Law.pr_exists_le_card_mul_const _ (guess (A.tree ω)))
    refine ⟨⟨((A.tree ω).asked (w ξ)).toFinset \ Z, sdiff_disjoint, ?_⟩, fun i hi => by simp [hi], right⟩
    exact (card_le_card sdiff_subset).trans ((List.toFinset_card_le _).trans ((A.atMost ω).length_le _))
  rw [mul_one_div, le_div_iff₀ (by positivity), Nat.cast_succ] at this
  rw [div_lt_iff₀ pos] at ht
  linarith

theorem to_standard (h : Tests q ρ C μ) : IsLocallyDecodable q ρ C := by
  refine isLocallyDecodable_iff.mpr fun j Z hZ => ?_
  obtain ⟨A,p,_,_,hs,hp,pos,hA⟩ := h j Z hZ
  exact span_on_region j Z A p hs hp pos hA

theorem tests_iff (hμ : μ ≠ 0) : Tests q ρ C μ ↔ IsLocallyDecodable q ρ C :=
  ⟨to_standard, fun h => from_standard h hμ⟩

/-- The constant from Theorem 1.2 is uniform even in the measure used for testing. -/
theorem length_on_regions (h : LengthBound) (q : ℕ) (hq : 2 ≤ q) :
    ∃ c > (0 : ℝ), ∀ (𝔽 : Type) [RCLike 𝔽] [MeasurableSpace 𝔽] [MeasurableAdd 𝔽]
      (k n : ℕ) (ρ : ℝ) (C : (Fin k → 𝔽) →ₗ[𝔽] Fin n → 𝔽)
      (μ : Measure (Fin k → 𝔽)) [SFinite μ] [Measure.IsAddLeftInvariant μ],
        Tests q ρ C μ → 4 * q ≤ ρ * k →
          c * logb 2 (ρ * k / q) ^ (q / (q - 1) : ℝ) / logb 2 (logb 2 (ρ * k / q)) ≤ logb 2 n := by
  obtain ⟨c,hc,main⟩ := h q hq
  refine ⟨c,hc,?_⟩
  intro F _ _ _ k n ρ C μ _ _ test
  exact main F k n ρ C (to_standard test)

/-- Usual Lebesgue volume, with no extra assumption on the decoder. -/
theorem real_case (C : (Fin k → ℝ) →ₗ[ℝ] Fin n → ℝ) :
    Tests q ρ C volume ↔ IsLocallyDecodable q ρ C :=
  tests_iff (NeZero.ne _)

theorem complex_case (C : (Fin k → ℂ) →ₗ[ℂ] Fin n → ℂ) :
    Tests q ρ C volume ↔ IsLocallyDecodable q ρ C :=
  tests_iff (NeZero.ne _)


section
omit [MeasurableSpace 𝔽] [MeasurableAdd 𝔽]
/-- If any single clean entry determines a restricted message, the identity
map suffices on that set. Compare the pinned Decoder.sample_outputs. -/
def single [NeZero n] (g : Fin n → 𝔽 → 𝔽) : Decoder 𝔽 n 1 where
  Ω := Fin n
  coins := (unif (Fin n)).toMeasure
  tree i := .ask i fun y => .ret (g i y)
  atMost _ _ := by simp

theorem restricted [NeZero n] (s : Set (Fin n → 𝔽)) (g : Fin n → 𝔽 → Fin n → 𝔽)
    (read : ∀ x ∈ s, ∀ i, g i (x i) = x) :
    ∃ A : Fin n → Decoder 𝔽 n 1, ∀ x ∈ s, ∀ j w,
      hammingDist w x ≤ ρ * n → (A j).Outputs w (x j) (1 - ρ) := by
  refine ⟨fun j => single (fun i y => g i y j), ?_⟩
  intro x hx j w close
  refine ⟨{i | ¬w i ≠ x i}, trivial, ?_, ?_⟩
  · refine le_trans ?_ ((unif (Fin n)).toMeasure_real .of_discrete).ge
    refine le_trans (sub_le_sub_left ?_ 1) (Law.pr_not _ fun i => w i ≠ x i).ge
    rwa [pr_unif, Fintype.card_fin, div_le_iff₀ (Nat.cast_pos.2 (NeZero.pos n))]
  · intro i hi
    change g i (w i) j = x j
    rw [not_not.1 hi, read x hx i]

/-- Recheck the identity-code obstruction from RealLDC.Sanity directly on
the original definitions. No bound on the number of queries is needed. -/
theorem identity_fails [NeZero n] (hρ : 1 ≤ ρ * n) :
    ¬IsLocallyDecodable q ρ (LinearMap.id : (Fin n → 𝔽) →ₗ[𝔽] Fin n → 𝔽) := fun h => by
  obtain ⟨σ, ⟨avoids, -⟩, decodes⟩ := h.exists_decodes 0 (Z := {0}) (by simpa using hρ)
  obtain ⟨T, -, run⟩ := decodes.exists_tree
  have hidden (v) (hv : v ∈ σ) : v ≠ 0 := fun e => disjoint_singleton_right.1 avoids (e ▸ hv)
  simpa using (run 0 0 fun _ _ => rfl).symm.trans (run (Pi.single 0 1) 0 fun v hv => by simp [hidden v hv])

end

#print axioms restricted
#print axioms identity_fails
#print axioms from_standard
#print axioms span_on_region
#print axioms to_standard
#print axioms tests_iff
#print axioms length_on_regions
#print axioms real_case
#print axioms complex_case
end RealLDC.Regional
