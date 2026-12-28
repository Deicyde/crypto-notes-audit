import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Separation.Hausdorff

/- X can be the source realization with its own subspace topology.
   The cell is not required to be open in X. -/
namespace PLCells
open Set

variable {X Y I : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [Finite I] {f : X → Y} {A : I → X → Y} {S : Set X}

/-- On a connected sign cell the formula chosen at one point works
throughout the closed cell, even when some formulas coincide there. -/
theorem fixed [T2Space Y] (hf : Continuous f) (ha : ∀ i, Continuous (A i))
    (hs : IsPreconnected S)
    (coincide : ∀ i j, ∀ x ∈ S, A i x = A j x → EqOn (A i) (A j) S)
    (choice : ∀ x ∈ S, ∃ i, f x = A i x)
    {z : X} (hz : z ∈ S) {i : I} (hi : f z = A i z) :
    EqOn f (A i) (closure S) := by
  classical
  let U : Set X := {x | f x = A i x}
  let V : Set X := ⋃ j : {j // ¬EqOn (A j) (A i) S}, {x | f x = A j.val x}
  have hv : IsClosed V := isClosed_iUnion_of_finite fun j => isClosed_eq hf (ha j.val)
  have cover : S ⊆ U ∪ V := by
    intro x hx
    obtain ⟨j, hj⟩ := choice x hx
    by_cases he : EqOn (A j) (A i) S
    · exact Or.inl (hj.trans (he hx))
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j, he⟩, hj⟩)
  refine Set.EqOn.closure ?_ hf (ha i)
  intro x hx
  rcases cover hx with h | h
  · exact h
  obtain ⟨y, hy, hu, hv'⟩ := isPreconnected_closed_iff.mp hs U V
    (isClosed_eq hf (ha i)) hv cover ⟨z, hz, hi⟩ ⟨x, hx, h⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp hv'
  exact (j.property (coincide _ _ y hy ((show f y = A j.val y from hj).symm.trans hu))).elim

/-- Conversely, a closed cover labelled by mutually compatible continuous
formulas gives a continuous function. No global extension beyond X is needed. -/
theorem glue {J : Type} [Finite J] (C : J → Set X) (hC : ∀ j, IsClosed (C j))
    (cover : ∀ x, ∃ j, x ∈ C j) (g : J → X → Y)
    (hg : ∀ j, Continuous (g j))
    (overlap : ∀ i j, EqOn (g i) (g j) (C i ∩ C j)) :
    ∃ u : X → Y, Continuous u ∧ ∀ j, EqOn u (g j) (C j) := by
  choose idx hx using cover
  let u (x : X) := g (idx x) x
  have rule : ∀ j, EqOn u (g j) (C j) :=
    fun j x h => overlap (idx x) j ⟨hx x, h⟩
  refine ⟨u, continuous_iff_isClosed.mpr ?_, rule⟩
  intro F hF
  have eq : u ⁻¹' F = ⋃ j, C j ∩ g j ⁻¹' F := by
    ext x
    constructor
    · exact fun h => mem_iUnion.mpr ⟨idx x, hx x, h⟩
    · intro h
      obtain ⟨j, hj, hm⟩ := mem_iUnion.mp h
      exact (show u x ∈ F by rw [rule j hj]; exact hm)
  rw [eq]
  exact isClosed_iUnion_of_finite fun j => (hC j).inter (hF.preimage (hg j))

#print axioms fixed
#print axioms glue
end PLCells
