import Grid
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/- No measurability assumption on where a tape goes or how the tree acts.
   Only the successful coin events S are required to be measurable. -/
namespace Audit206
open MeasureTheory Cardinal Function Set

variable {Ω X : Type} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]

theorem one_fibre (H : Set Ω) (S : X → Set Ω) (hm : ∀ a, MeasurableSet (S a))
    (uniq : ∀ ω ∈ H, ∀ a b, ω ∈ S a → ω ∈ S b → a = b) :
    Set.Countable {a | 0 < μ (H ∩ S a)} := by
  let E (a : X) := toMeasurable μ H ∩ S a
  have sparse := Measure.countable_meas_pos_of_disjoint_iUnion₀ (μ := μ)
    (As := E) (fun a => ((measurableSet_toMeasurable μ H).inter (hm a)).nullMeasurableSet) (by
      intro a b hne
      change μ (E a ∩ E b) = 0
      have eq : E a ∩ E b = toMeasurable μ H ∩ (S a ∩ S b) := by
        ext ω
        exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.2⟩, fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩⟩
      rw [eq, Measure.measure_toMeasurable_inter_of_sFinite ((hm a).inter (hm b)) H]
      have empty : H ∩ (S a ∩ S b) = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω h => hne (uniq ω h.1 a b h.2.1 h.2.2)
      rw [empty, measure_empty])
  refine sparse.mono fun a ha => ?_
  change 0 < μ (toMeasurable μ H ∩ S a)
  rwa [Measure.measure_toMeasurable_inter_of_sFinite (hm a) H]

theorem grid_events {d : ℕ}
    (S : (Fin (d+1) → X) → Set Ω) (hm : ∀ x, MeasurableSet (S x))
    (hp : ∀ x, 0 < μ (S x))
    (H : Fin (d+1) → (Fin (d+1) → X) → Set Ω)
    (cover : ∀ x ω, ∃ i, ω ∈ H i x)
    (stable : ∀ i x a, H i (update x i a) = H i x)
    (uniq : ∀ i x, ∀ ω ∈ H i x, ∀ a b,
      ω ∈ S (update x i a) → ω ∈ S (update x i b) → a = b) :
    #X ≤ ℵ_ (d : Ordinal) := by
  apply grid d (fun i x => 0 < μ (H i x ∩ S x))
  · intro x
    by_contra! no
    have sub : S x ⊆ ⋃ i, H i x ∩ S x := by
      intro ω h
      obtain ⟨i,hi⟩ := cover x ω
      exact mem_iUnion.mpr ⟨i,hi,h⟩
    have zero : μ (⋃ i, H i x ∩ S x) = 0 :=
      measure_iUnion_null fun i => nonpos_iff_eq_zero.mp (no i)
    exact (hp x).ne' (measure_mono_null sub zero)
  · intro i x
    simp only [stable]
    exact one_fibre (H i x) (fun a => S (update x i a)) (fun a => hm _) (uniq i x)

#print axioms one_fibre
#print axioms grid_events
end Audit206
