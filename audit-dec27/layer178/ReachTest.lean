import GraphIsomorphism.Degree.Layers

noncomputable section
namespace GraphIsomorphism.Degree.Audit
open Equiv Finset PermGroups Pointwise Relation

variable {V : Type} [Fintype V] [DecidableEq V]
  {X Y : V → V → Bool} {v w : V} {g : Perm V}

/-- The forward argument is the row extension from the source's
mem_matched_iff (Degree/Layers.lean, lines 157–166, CC0).
It needs neither symmetry nor reversibility. -/
theorem fullRows (h : g ∈ matched X Y (component X v) (component Y w)) :
    g ∈ rooted X Y v (g v) (component X v) := by
  have iff {a} : g a ∈ component Y w ↔ a ∈ component X v := h.1 ▸ smul_mem_smul_finset_iff g
  refine ⟨rfl, fun a ha b => Bool.eq_iff_iff.2 ⟨fun edge => ?_, fun edge => ?_⟩⟩
  · exact (h.2 a ha b (iff.1 (mem_component.2 ((mem_component.1 (iff.2 ha)).tail edge)))).symm.trans edge
  · exact (h.2 a ha b (mem_component.2 ((mem_component.1 ha).tail edge))).trans edge

theorem filter_exact :
    g ∈ matched X Y (component X v) (component Y w) ↔
      ∃ u, component Y u = component Y w ∧ g ∈ rooted X Y v u (component X v) := by
  refine ⟨fun h => ⟨g v,(smul_component (fullRows h)).symm.trans h.1,fullRows h⟩,?_⟩
  rintro ⟨u,eq,h⟩
  exact ⟨(smul_component h).trans eq,fun a ha b _ => h.2 a ha b⟩

/-- Exact criterion for using all vertices of a reach set as candidates
for the image of a root, uniformly over all choices on the other side. -/
theorem root_rule (Y : V → V → Bool) :
    (∀ (X : V → V → Bool) (v w : V) (g : Perm V),
      g ∈ matched X Y (component X v) (component Y w) ↔
      ∃ u ∈ component Y w, g ∈ rooted X Y v u (component X v)) ↔
    ∀ w u, u ∈ component Y w → component Y u = component Y w := by
  constructor
  · intro rule w u reach
    have h := (rule Y u w 1).mpr ⟨u,reach,rfl,fun _ _ _ => rfl⟩
    simpa using h.1
  · intro rev X v w g
    rw [filter_exact]
    constructor
    · rintro ⟨u,eq,h⟩
      exact ⟨u,eq ▸ (show u ∈ component Y u from mem_component.2 .refl),h⟩
    · rintro ⟨u,reach,h⟩
      exact ⟨u,rev w u reach,h⟩

omit [DecidableEq V] in
theorem reversible (Y : V → V → Bool) :
    (∀ w u, u ∈ component Y w → component Y u = component Y w) ↔
    (∀ w u, u ∈ component Y w → w ∈ component Y u) := by
  refine ⟨fun h w u hu => ?_,fun h w u hu => ?_⟩
  · rw [h w u hu]
    exact mem_component.2 .refl
  · ext x
    rw [mem_component,mem_component]
    exact ⟨fun hx => (mem_component.1 hu).trans hx,fun hx => (mem_component.1 (h w u hu)).trans hx⟩

/-- This equivalence alone does not imply the reach sets are disjoint. -/
theorem componentwise_all :
    g ∈ componentwise (components X) (components Y) (matched X Y) ↔
    ∀ a b, Y (g a) (g b) = X a b := by
  refine forall_mem_image.trans ⟨fun h a => ?_,fun h a _ => ?_⟩
  · obtain ⟨_,mem,h⟩ := h (mem_univ a)
    obtain ⟨w,-,rfl⟩ := mem_image.1 mem
    exact (fullRows h).2 a (mem_component.2 .refl)
  · exact ⟨_,mem_image_of_mem _ (mem_univ (g a)),
      filter_exact.mpr ⟨g a,rfl,rfl,fun z _ => h z⟩⟩

theorem disjoint_iff (Y : V → V → Bool) :
    (∀ c ∈ components Y, ∀ e ∈ components Y, c ≠ e → Disjoint c e) ↔
    ∀ w u, u ∈ component Y w → component Y u = component Y w := by
  constructor
  · intro sep w u reach
    by_contra diff
    exact disjoint_left.mp (sep _ (mem_image_of_mem _ (mem_univ u)) _
      (mem_image_of_mem _ (mem_univ w)) diff) (mem_component.2 .refl) reach
  · intro closed c hc e he diff
    obtain ⟨w,-,rfl⟩ := mem_image.mp hc
    obtain ⟨u,-,rfl⟩ := mem_image.mp he
    exact disjoint_left.mpr fun {_} hw hu => diff ((closed _ _ hw).symm.trans (closed _ _ hu))

#print axioms fullRows
#print axioms filter_exact
#print axioms root_rule
#print axioms reversible
#print axioms componentwise_all
#print axioms disjoint_iff
end GraphIsomorphism.Degree.Audit
