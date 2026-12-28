import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Order.Monotone
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/- Four definitions and one statement from the CC0 Note 215 at
a9d52cd52f439085d5bcb306a8c318cd258878e9, in an isolated namespace.
Definitions.lean lines 138–151 and Statements.lean lines 187–191. -/
noncomputable section
namespace Check215
open Finset
open scoped Pointwise Classical

variable {ι κ : Type}

/-- An integer vector, as a real vector. -/
def toReal (z : κ → ℤ) : κ → ℝ := fun j => z j

/-- The vectors with indices in `T` form a basis of the real space. -/
def IsBasis (b : ι → κ → ℤ) (T : Finset ι) : Prop :=
  LinearIndepOn ℝ (toReal ∘ b) T ∧ Submodule.span ℝ (toReal ∘ b '' T) = ⊤

/-- The convex hull of the indicator vectors of the bases. It is empty unless the vectors span the space. -/
def basePolytope (b : ι → κ → ℤ) : Set (ι → ℝ) := convexHull ℝ {w | ∃ T, IsBasis b T ∧ w = Set.indicator T 1}

/-- The translates of `K` by the integer vectors cover the space. -/
def CoversSpace (K : Set (κ → ℝ)) : Prop := K + Set.range toReal = Set.univ

/-- **Corollary 7.2.** If any `d` of `N` vectors in ℤ^d are linearly independent, their zonotope has covering radius at most
`d / N`: it still covers the space when it is shrunk by this factor. -/
def CoveringRadius : Prop :=
  ∀ (N d : ℕ) (b : Fin N → Fin d → ℤ), 1 ≤ d → d ≤ N → (∀ T : Finset (Fin N), #T = d → LinearIndepOn ℝ (toReal ∘ b) T) →
    CoversSpace ((d / N : ℝ) • ∑ i, segment ℝ 0 (toReal (b i)))

/-- The explicit spanning hypothesis in Theorem 7.1 follows from base membership. -/
theorem span_of_membership (b : ι → κ → ℤ) (w : ι → ℝ) (hw : w ∈ basePolytope b) :
    Submodule.span ℝ (Set.range (toReal ∘ b)) = ⊤ := by
  by_contra h
  have noBases : {x | ∃ T, IsBasis b T ∧ x = Set.indicator T 1} = (∅ : Set (ι → ℝ)) := by
    apply Set.eq_empty_of_forall_notMem
    rintro _ ⟨T, hT, -⟩
    apply h
    apply top_unique
    rw [← hT.2]
    exact Submodule.span_mono (Set.image_subset_range _ _)
  simp [basePolytope, noBases] at hw

theorem lattice_closed : IsClosed (Set.range (@toReal κ)) :=
  (Topology.IsClosedEmbedding.piMap fun _ : κ => Int.isClosedEmbedding_coe_real).isClosed_range

/-- All nonnegative covering scales, without first assuming they have a least element. -/
def scales (K : Set (κ → ℝ)) : Set ℝ := {r | 0 ≤ r ∧ CoversSpace (r • K)}

/-- For each fixed target the witness ranges over a compact set, so projection is closed. -/
theorem scales_closed {K : Set (κ → ℝ)} (hk : IsCompact K) : IsClosed (scales K) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let P (y : κ → ℝ) := {p : ℝ × K | y - p.1 • (p.2 : κ → ℝ) ∈ Set.range toReal}
  have closed (y : κ → ℝ) : IsClosed (P y) :=
    lattice_closed.preimage (continuous_const.sub
      (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)))
  have rearrange : scales K = Set.Ici 0 ∩ ⋂ y : κ → ℝ, Prod.fst '' P y := by
    ext r
    simp only [scales, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ici, Set.mem_iInter]
    refine and_congr_right fun _ => ⟨fun hc y => ?_, fun ha => ?_⟩
    · have hy : y ∈ r • K + Set.range toReal := by
        rw [show r • K + Set.range toReal = Set.univ from hc]
        exact Set.mem_univ y
      obtain ⟨_, ⟨x, hx, rfl⟩, z, hz, rfl⟩ := hy
      refine ⟨(r, ⟨x, hx⟩), ?_, rfl⟩
      change r • x + z - r • x ∈ Set.range toReal
      simpa only [add_sub_cancel_left] using hz
    · apply Set.eq_univ_of_forall
      intro y
      obtain ⟨⟨s, x⟩, hz, rfl⟩ := ha y
      refine ⟨_, ⟨_, x.property, rfl⟩, y - s • (x : κ → ℝ), hz, ?_⟩
      change s • (x : κ → ℝ) + (y - s • (x : κ → ℝ)) = y
      rw [add_comm, sub_add_cancel]
  rw [rearrange]
  exact isClosed_Ici.inter (isClosed_iInter fun y => isClosedMap_fst_of_compactSpace _ (closed y))

/-- The Minkowski sum used by Corollary 7.2, including zero and parallel generators. -/
theorem shape (v : ι → κ → ℝ) (s : Finset ι) :
    IsCompact (∑ i ∈ s, segment ℝ 0 (v i)) ∧
    Convex ℝ (∑ i ∈ s, segment ℝ 0 (v i)) ∧ (0 : κ → ℝ) ∈ ∑ i ∈ s, segment ℝ 0 (v i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact ⟨isCompact_singleton, convex_singleton _, Set.mem_singleton _⟩
  | @insert a s ha ih =>
    have hc : IsCompact (segment ℝ 0 (v a)) := by
      rw [← convexHull_pair]
      exact (Set.finite_singleton _ |>.insert _).isCompact_convexHull ℝ
    rw [sum_insert ha]
    exact ⟨hc.add ih.1, (convex_segment (𝕜 := ℝ) _ _).add ih.2.1,
      ⟨0, left_mem_segment _ _ _, 0, ih.2.2, zero_add _⟩⟩

theorem least_iff {K : Set (κ → ℝ)} (hk : IsCompact K) (hc : Convex ℝ K) (hz : 0 ∈ K)
    {t : ℝ} (ht : 0 ≤ t) :
    CoversSpace (t • K) ↔ ∃ r, IsLeast (scales K) r ∧ r ≤ t := by
  constructor
  · intro h
    have ht' : t ∈ scales K := ⟨ht, h⟩
    have hmin := (scales_closed hk).isLeast_csInf ⟨t, ht'⟩ ⟨0, fun _ h' => h'.1⟩
    exact ⟨_, hmin, hmin.2 ht'⟩
  · rintro ⟨r, hr, hrt⟩
    have grow : r • K ⊆ t • K := by
      rcases ht.eq_or_lt with he | hp
      · rw [le_antisymm hrt (he ▸ hr.1.1)]
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨_, (hc.starConvex hz).smul_mem hx (div_nonneg hr.1.1 hp.le)
        ((div_le_one hp).mpr hrt), ?_⟩
      change t • ((r / t) • x) = r • x
      rw [smul_smul, mul_div_cancel₀ _ hp.ne']
    exact Set.eq_univ_of_subset (Set.add_subset_add_right grow) hr.1.2

/-- The paper's bound with the least scale explicitly attained. -/
def PaperBound : Prop :=
  ∀ (N d : ℕ) (b : Fin N → Fin d → ℤ), 1 ≤ d → d ≤ N → (∀ T : Finset (Fin N), #T = d → LinearIndepOn ℝ (toReal ∘ b) T) →
    ∃ r, IsLeast (scales (∑ i, segment ℝ 0 (toReal (b i)))) r ∧ r ≤ (d / N : ℝ)

theorem exact_translation : CoveringRadius ↔ PaperBound := by
  unfold CoveringRadius PaperBound
  apply forall_congr'
  intro N
  apply forall_congr'
  intro d
  apply forall_congr'
  intro b
  have hs := shape (toReal ∘ b) univ
  exact imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ =>
    least_iff hs.1 hs.2.1 hs.2.2 (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

#print axioms span_of_membership
#print axioms lattice_closed
#print axioms scales_closed
#print axioms shape
#print axioms least_iff
#print axioms exact_translation
end Check215
