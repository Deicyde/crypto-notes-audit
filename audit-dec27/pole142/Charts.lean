import Base

/-! The local punctured-neighbourhood test uses only a single chart at
the chosen point. No condition on the rest of the space is needed. -/
namespace Audit142
open FourSphere FourSphere.SimplicialComplex Set Topology

theorem local_of_chart {X H : Type} [TopologicalSpace X] [TopologicalSpace H]
    (model : PuncturedSimplyConnected H) (e : OpenPartialHomeomorph X H)
    {o : X} (ho : o ∈ e.source) : LocalTest o := by
  intro U hU
  have near : e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (e o) :=
    Filter.inter_mem (e.open_target.mem_nhds (e.map_source ho)) (e.tendsto_symm ho hU)
  obtain ⟨V, hV, sub, simple⟩ := model (e o) _ near
  let W := e.source ∩ e ⁻¹' V
  have small : W ⊆ U := by
    intro x hx
    have mem : e.symm (e x) ∈ U := (sub hx.2).2
    rwa [e.left_inv hx.1] at mem
  refine ⟨W, Filter.inter_mem (e.open_source.mem_nhds ho) (e.continuousAt ho hV), small, ?_⟩
  have image_eq : e '' (W \ {o}) = V \ {e o} := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx.1.2, fun eq => hx.2 (e.injOn hx.1.1 ho eq)⟩
    · intro hz
      have ht : z ∈ e.target := (sub hz.1).1
      refine ⟨e.symm z, ⟨⟨e.map_target ht, ?_⟩, ?_⟩, e.right_inv ht⟩
      · rw [mem_preimage, e.right_inv ht]
        exact hz.1
      · intro eq
        exact hz.2 ((e.right_inv ht).symm.trans (congrArg e eq))
  have inside : W \ {o} ⊆ e.source := fun _ hx => hx.1.1
  let f := e.homeomorphOfImageSubsetSource inside image_eq
  exact f.toHomotopyEquiv.simplyConnectedSpace_iff.2 simple

theorem local_of_atlas {X H : Type} [TopologicalSpace X] [TopologicalSpace H]
    (model : PuncturedSimplyConnected H) [ChartedSpace H X] (o : X) : LocalTest o :=
  local_of_chart model (chartAt H o) (mem_chart_source H o)

#print axioms local_of_chart
#print axioms local_of_atlas
end Audit142
