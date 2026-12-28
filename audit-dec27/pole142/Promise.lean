import FourSphere.Consequences.FiveManifolds
import Shell
import Charts

/- A promised instance of Corollary 7.4. All data on the tape are still
   just the faces. Vertex zero has a fixed label, even on negative inputs. -/
noncomputable section
namespace Audit142
open FourSphere FourSphere.SimplicialComplex Set Topology Complexity

def Promised (K : FourSphere.SimplicialComplex) : Prop :=
  K.HasDimension 5 ∧ ∃ M : TriangulatedManifold 4, M.1.HasHomologyOfSphere 4 ∧ K = M.1.suspension

abbrev Input := {K : FourSphere.SimplicialComplex // Promised K}

def suspend (M : TriangulatedManifold 4) (hom : M.1.HasHomologyOfSphere 4) : Input :=
  ⟨M.1.suspension, M.hasDimension.suspension, M, hom, rfl⟩

theorem cases_input (K : Input) :
    ∃ (M : TriangulatedManifold 4) (hom : M.1.HasHomologyOfSphere 4), K = suspend M hom := by
  obtain ⟨M, hom, eq⟩ := K.2.2
  exact ⟨M, hom, Subtype.ext eq⟩

def marked (K : Input) : K.1.space :=
  ⟨withPoles 1 0 0, by
    obtain ⟨M, hom, rfl⟩ := cases_input K
    exact (pole M.1 M.2.2.nonempty).2⟩

def ShellPass (K : Input) : Prop :=
  ∃ V ∈ 𝓝 (marked K), V ⊆ {x | 0 < x.1 0} ∧ IsSimplyConnected (V \ {marked K})

theorem pass_of_local (K : Input) (h : LocalTest (marked K)) : ShellPass K := by
  obtain ⟨M, hom, rfl⟩ := cases_input K
  exact h _ (star_near M.1 M.2.2.nonempty)

theorem pl_local (K : Input) (h : IsPLManifold 5 K.1.space) : LocalTest (marked K) := by
  obtain ⟨charts⟩ := nonempty_chartedSpace h
  exact local_of_atlas (puncturedSimplyConnected_euclideanSpace (n := 5) (by decide)) (marked K)

theorem simple_of_pass (M : TriangulatedManifold 4) (hom : M.1.HasHomologyOfSphere 4)
    (pass : ShellPass (suspend M hom)) : IsSimplyConnected M.1.space := by
  obtain ⟨V, near, north, simple⟩ := pass
  exact of_shell M.2.2 (V := V) near north simple

theorem standard_of_sphere (M : TriangulatedManifold 4) (hom : M.1.HasHomologyOfSphere 4)
    (h : PLHomeomorphic M.1.space (standardSphere 4)) :
    IsPLManifold 5 (suspend M hom).1.space :=
  ((plHomeomorphic_suspension M.2.2.nonempty h).trans (suspension_simplexBoundary 5)).symm.isPLManifold
    (isFiniteDimensional _) (isFiniteDimensional _) (isPLManifold_standardSphere 5)

theorem face_map : TuringComputable fun M : TriangulatedManifold 4 => suspensionFaces M.1.faces := by
  have := turingComputable_faces
  unfold suspensionFaces
  computable

/-- A decider need only be right on the promised suspensions. The yes and
    no requirements concern different predicates and require no converses. -/
theorem undecidable (reduction : SphereReduction) (S : Set Input)
    (yes : ∀ K, IsPLManifold 5 K.1.space → K ∈ S) (necessary : ∀ K ∈ S, ShellPass K) :
    ¬DecidableFrom (·.1.faces) S := by
  obtain ⟨n, relators, no⟩ := novikov_boone
  obtain ⟨M, comp, spec⟩ := reduction n relators
  let F (w : Word n) := suspend (M w) (spec w).1
  have hf : TuringComputable F := show TuringComputable (fun w => suspensionFaces (M w).1.faces) from
    face_map.comp (computable_faces.1 comp)
  refine fun dec => not_isDecidable_of_reduction no F hf (fun w =>
    ⟨fun h => yes _ (standard_of_sphere (M w) _ ((spec w).2.1 h)), fun mem => by_contra fun h => ?_⟩)
    (decidableFrom_faces.1 dec)
  obtain ⟨x, free⟩ := (spec w).2.2 h
  have := (simple_of_pass (M w) (spec w).1 (necessary _ mem)).simplyConnectedSpace
  exact free.not_commutative ⟨⟨fun _ _ => Subsingleton.elim _ _⟩⟩

theorem undecidable_local (reduction : SphereReduction) :
    ¬DecidableFrom (·.1.faces) {K : Input | LocalTest (marked K)} :=
  undecidable reduction _ pl_local pass_of_local

theorem undecidable_shell (reduction : SphereReduction) :
    ¬DecidableFrom (·.1.faces) {K : Input | ShellPass K} :=
  undecidable reduction _ (fun K h => pass_of_local K (pl_local K h)) fun _ h => h

def HasChart (H : Type) [TopologicalSpace H] (K : Input) : Prop :=
  ∃ e : OpenPartialHomeomorph K.1.space H, marked K ∈ e.source

theorem undecidable_chart (reduction : SphereReduction) {H : Type} [TopologicalSpace H]
    (model : PuncturedSimplyConnected H)
    (atlas : ∀ K : Input, IsPLManifold 5 K.1.space → Nonempty (ChartedSpace H K.1.space)) :
    ¬DecidableFrom (·.1.faces) {K : Input | HasChart H K} := by
  refine undecidable reduction _ (fun K h => ?_) (fun K h => ?_)
  · obtain ⟨charts⟩ := atlas K h
    exact ⟨chartAt H (marked K), mem_chart_source _ _⟩
  · obtain ⟨e, ho⟩ := h
    exact pass_of_local K (local_of_chart model e ho)

theorem undecidable_either_chart (reduction : SphereReduction) :
    (¬DecidableFrom (·.1.faces) {K : Input | HasChart (EuclideanSpace ℝ (Fin 5)) K}) ∧
    (¬DecidableFrom (·.1.faces) {K : Input | HasChart (EuclideanHalfSpace 5) K}) :=
  ⟨undecidable_chart reduction (puncturedSimplyConnected_euclideanSpace (by decide))
     (fun _ => nonempty_chartedSpace),
   undecidable_chart reduction (puncturedSimplyConnected_euclideanHalfSpace (by decide))
     (fun _ => nonempty_chartedSpace_halfSpace)⟩

#print axioms cases_input
#print axioms marked
#print axioms pass_of_local
#print axioms pl_local
#print axioms simple_of_pass
#print axioms standard_of_sphere
#print axioms face_map
#print axioms undecidable
#print axioms undecidable_local
#print axioms undecidable_shell
#print axioms undecidable_chart
#print axioms undecidable_either_chart
end Audit142
end
