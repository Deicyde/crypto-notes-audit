import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Fin.Tuple.Basic

/-! Positive-measure message sets contain the finite arrays needed in Note 206.
No measurability is required of a decoder as a function of the message. -/
open MeasureTheory Function Finset

namespace MessageArrays
variable {G : Type} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G]
  {μ : Measure G} [SFinite μ] [Measure.IsAddLeftInvariant μ]

/-- Two different translates have positive overlap, even when the translation
map is not injective. No finiteness assumption on the set itself. -/
theorem overlap {s : Set G} (hs : MeasurableSet s) (hp : 0 < μ s) (v : ℝ → G) :
    ∃ a b : ℝ, a < b ∧
      0 < μ (((v a + ·) ⁻¹' s) ∩ ((v b + ·) ⁻¹' s)) := by
  let A (a : ℝ) := ((v a + ·) ⁻¹' s)
  have hm (a : ℝ) : MeasurableSet (A a) := hs.preimage (measurable_const_add _)
  have he (a : ℝ) : 0 < μ (A a) := by simpa [A] using hp
  by_contra no
  have hz {a b : ℝ} (hlt : a < b) : μ (A a ∩ A b) = 0 :=
    nonpos_iff_eq_zero.mp (not_lt.mp fun h => no ⟨a,b,hlt,h⟩)
  have h := Measure.countable_meas_pos_of_disjoint_iUnion₀ (μ := μ)
    (As := A) (fun a => (hm a).nullMeasurableSet) (by
      intro a b hne
      change μ (A a ∩ A b) = 0
      rcases hne.lt_or_gt with h|h
      · exact hz h
      · rw [Set.inter_comm]
        exact hz h)
  exact (Set.not_countable_univ (α := ℝ)) (h.mono (fun a _ => he a))

/-- An arbitrary prescribed number of offset choices in one direction with
a common positive-measure region of permissible base points. -/
theorem line {s : Set G} (hs : MeasurableSet s) (hp : 0 < μ s) (v : ℝ →+ G) (t : ℕ) :
    ∃ (a : Fin (t + 1) → ℝ) (B : Set G), Injective a ∧ MeasurableSet B ∧
      0 < μ B ∧ ∀ i x, x ∈ B → v (a i) + x ∈ s := by
  induction t with
  | zero =>
    refine ⟨fun _ => 0, s, fun i j _ => Fin.ext (by omega), hs, hp, ?_⟩
    simp
  | succ t ih =>
    obtain ⟨a,B,hi,hm,hp',hall⟩ := ih
    obtain ⟨u,w,lt,ok⟩ := overlap hm hp' v
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image univ a univ_nonempty
    let f : Fin (t+1) → ℝ := fun i => a i + u
    have inj : Injective f := fun _ _ h => hi (add_right_cancel h)
    have out : a j + w ∉ Set.range f := by
      rintro ⟨i,e⟩
      exact (add_lt_add_of_le_of_lt (hj i (mem_univ i)) lt).ne e
    refine ⟨Fin.snoc f (a j + w), _, Fin.snoc_injective_of_injective inj out, ?_, ok, ?_⟩
    · exact (hm.preimage (measurable_const_add _)).inter
        (hm.preimage (measurable_const_add _))
    · intro i x hx
      induction i using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last, map_add, add_assoc]
        exact hall j _ hx.2
      | cast i =>
        rw [Fin.snoc_castSucc]
        simp only [f, map_add, add_assoc]
        exact hall i _ hx.1

/-- Choose all the independent offset lists. The resulting messages themselves
need not be distinct. Each coordinate of the array has its own injectivity. -/
theorem grid {ι : Type} {s : Set G} (hs : MeasurableSet s) (hp : 0 < μ s)
    (v : ι → ℝ →+ G) (t : ℕ) (I : Finset ι) :
    ∃ (x : G) (a : ι → Fin (t + 1) → ℝ), (∀ i, Injective (a i)) ∧
      ∀ z : ι → Fin (t + 1), (∑ i ∈ I, v i (a i (z i))) + x ∈ s := by
  classical
  induction I using Finset.induction_on generalizing s with
  | empty =>
    obtain ⟨x,hx⟩ := MeasureTheory.nonempty_of_measure_ne_zero hp.ne'
    refine ⟨x, fun _ j => (j.val : ℝ), fun _ i j h => Fin.ext (Nat.cast_injective h), ?_⟩
    simpa using hx
  | @insert i I hn ih =>
    obtain ⟨b,B,hb,hm,hp',hall⟩ := line hs hp (v i) t
    obtain ⟨x,a,ha,hit⟩ := ih hm hp'
    refine ⟨x, update a i b, ?_, ?_⟩
    · intro j
      by_cases hij : j = i
      · subst j
        simpa using hb
      · rw [update_of_ne hij]
        exact ha j
    · intro z
      rw [sum_insert hn, update_self, add_assoc]
      have eq : (∑ j ∈ I, v j (update a i b j (z j))) = ∑ j ∈ I, v j (a j (z j)) := by
        apply sum_congr rfl
        intro j hj
        have hji : j ≠ i := by rintro rfl; contradiction
        rw [update_of_ne hji]
      rw [eq]
      exact hall (z i) _ (hit z)

#print axioms overlap
#print axioms line
#print axioms grid
end MessageArrays
