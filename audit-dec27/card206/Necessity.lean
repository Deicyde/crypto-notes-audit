import RealLDC.Codes.Decoders
import Events

/- Same decoder and budget as in Definition 1.1, but with the positive
   lower bound chosen separately for each individual input. -/
noncomputable section
namespace Audit206
open Finset MeasureTheory Function RealLDC
open Cryptography (QueryAlg)
open scoped Cardinal

variable {𝔽 : Type} [RCLike 𝔽] {k n q d : ℕ} {ρ : ℝ}
  {C : (Fin k → 𝔽) →ₗ[𝔽] Fin n → 𝔽} {j : Fin k} {Z : Finset (Fin n)}

def PointwiseSuccess (q : ℕ) (ρ : ℝ) (C : (Fin k → 𝔽) →ₗ[𝔽] Fin n → 𝔽) : Prop :=
  ∃ A : Fin k → Decoder 𝔽 n q, ∀ x j w, hammingDist w (C x) ≤ ρ * n →
    ∃ ε > 0, (A j).Outputs w (x j) ε

theorem from_uniform (h : IsLocallyDecodable q ρ C) : PointwiseSuccess q ρ C := by
  obtain ⟨ε,pos,A,good⟩ := h
  exact ⟨A,fun x j w h => ⟨ε,pos,good x j w h⟩⟩

def Options (q : ℕ) (Z : Finset (Fin n)) : Set (Finset (Fin n)) :=
  {σ | Disjoint σ Z ∧ σ.card ≤ q}

def Directions (C : (Fin k → 𝔽) →ₗ[𝔽] Fin n → 𝔽) (j : Fin k)
    (q : ℕ) (Z : Finset (Fin n)) (m : Fin (d+1) → Fin k → 𝔽) : Prop :=
  (∀ i, m i j = 1) ∧ ∀ σ ∈ Options q Z, ∃ i, ∀ v ∈ σ, C (m i) v = 0

theorem necessity (h : PointwiseSuccess q ρ C) (hz : (Z.card : ℝ) ≤ ρ * n)
    {m : Fin (d+1) → Fin k → 𝔽} (directions : Directions C j q Z m) :
    Cardinal.mk 𝔽 ≤ ℵ_ (d : Ordinal) := by
  classical
  obtain ⟨A,hA⟩ := h
  obtain ⟨one,hide⟩ := directions
  let x (ξ : Fin (d+1) → 𝔽) : Fin k → 𝔽 := ∑ i, ξ i • m i
  let w (ξ : Fin (d+1) → 𝔽) (v : Fin n) := if v ∈ Z then 0 else C (x ξ) v
  have vary (ξ i a) : x (update ξ i a) = a • m i + ∑ t ∈ univ.erase i, ξ t • m t := by
    simp only [x]
    rw [← add_sum_erase _ _ (mem_univ i), update_self,
      sum_congr rfl fun t ht => by rw [update_of_ne (ne_of_mem_erase ht)]]
  have events (ξ) : ∃ s, MeasurableSet s ∧ 0 < (A j).coins s ∧
      ∀ ω ∈ s, ((A j).tree ω).run (w ξ) = x ξ j := by
    have close : (hammingDist (w ξ) (C (x ξ)) : ℝ) ≤ ρ * n := by
      refine le_trans (Nat.cast_le.2 (card_le_card fun v hv => ?_)) hz
      exact by_contra fun out => (mem_filter.1 hv).2 (ite_eq_right out)
    obtain ⟨ε,pos,s,meas,le,right⟩ := hA _ j _ close
    exact ⟨s,meas,pos_iff_ne_zero.mpr fun zero =>
      (pos.trans_le le).ne' ((measureReal_eq_zero_iff (measure_ne_top _ _)).mpr zero),right⟩
  choose S meas pos right using events
  let H (i : Fin (d+1)) (ξ : Fin (d+1) → 𝔽) : Set (A j).Ω :=
    {ω | ∀ v ∈ ((A j).tree ω).asked (w ξ), v ∈ Z ∨ C (m i) v = 0}
  have same (i ξ a b v) (hv : v ∈ Z ∨ C (m i) v = 0) :
      w (update ξ i a) v = w (update ξ i b) v := by
    rcases hv with h|h <;> simp [w,vary,h]
  have stable (i ξ a) : H i (update ξ i a) = H i ξ := by
    have sub (u v) : H i (update ξ i u) ⊆ H i (update ξ i v) := by
      intro ω h t ht
      apply h t
      rwa [QueryAlg.asked_congr (A := (A j).tree ω) (O := w (update ξ i u))
        (O' := w (update ξ i v)) fun r hr => same i ξ v u r (h r hr)] at ht
    simpa only [update_eq_self] using Set.Subset.antisymm (sub a (ξ i)) (sub (ξ i) a)
  apply grid_events S meas pos H _ stable
  · intro i ξ ω hon a b ha hb
    have stay : ω ∈ H i (update ξ i b) := by rwa [stable]
    have eq : x (update ξ i a) j = x (update ξ i b) j :=
      (right _ ω ha).symm.trans ((QueryAlg.run_congr fun v hv =>
        same i ξ a b v (stay v hv)).trans (right _ ω hb))
    simpa [vary, one] using eq
  · intro ξ ω
    let L := ((A j).tree ω).asked (w ξ)
    have small : L.toFinset.card ≤ q :=
      (List.toFinset_card_le _).trans (((A j).atMost ω).length_le _)
    obtain ⟨i,hi⟩ := hide (L.toFinset \ Z) ⟨sdiff_disjoint, (card_le_card sdiff_subset).trans small⟩
    exact ⟨i,fun v hv => or_iff_not_imp_left.mpr fun out => hi v
      (mem_sdiff.mpr ⟨List.mem_toFinset.mpr hv,out⟩)⟩

def CardinalTest (q : ℕ) (ρ : ℝ) (C : (Fin k → 𝔽) →ₗ[𝔽] Fin n → 𝔽) : Prop :=
  ∀ j (Z : Finset (Fin n)), (Z.card : ℝ) ≤ ρ * n →
    ∀ (d : ℕ) (m : Fin (d+1) → Fin k → 𝔽), Directions C j q Z m →
      Cardinal.mk 𝔽 ≤ ℵ_ (d : Ordinal)

theorem required (h : PointwiseSuccess q ρ C) : CardinalTest q ρ C :=
  fun _ _ hz _ _ hm => necessity h hz hm

theorem to_uniform (large : ∀ d : ℕ, ℵ_ (d : Ordinal) < Cardinal.mk 𝔽)
    (h : CardinalTest q ρ C) : IsLocallyDecodable q ρ C := by
  apply isLocallyDecodable_iff.mpr
  intro j Z hz
  by_contra none
  let I := ↥(Options q Z)
  have someI : Nonempty I := ⟨⟨∅, by simp [Options]⟩⟩
  classical
  let : Fintype I := Fintype.ofFinite I
  obtain ⟨d,size⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.mpr someI).ne'
  let e := Fintype.equivFinOfCardEq size
  choose m one zero using fun σ : I => exists_invisible (C := C) (j := j) (σ := σ.val)
    fun good => none ⟨σ.val,σ.property,good⟩
  apply (large d).not_ge
  apply h j Z hz d (fun i => m (e.symm i))
  refine ⟨fun i => one _,fun σ hσ => ⟨e ⟨σ,hσ⟩,?_⟩⟩
  simpa only [Equiv.symm_apply_apply] using zero ⟨σ,hσ⟩

theorem unbounded_index (large : ∀ d : ℕ, ℵ_ (d : Ordinal) < Cardinal.mk 𝔽) :
    PointwiseSuccess q ρ C ↔ IsLocallyDecodable q ρ C :=
  ⟨fun h => to_uniform large (required h), from_uniform⟩

#print axioms from_uniform
#print axioms necessity
#print axioms required
#print axioms to_uniform
#print axioms unbounded_index
end Audit206
