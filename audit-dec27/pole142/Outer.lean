import Promise
import Deletion

/- The quantifier over neighbourhoods cannot be dropped. -/
noncomputable section
namespace Audit142
open FourSphere FourSphere.SimplicialComplex Set Topology Complexity

def SomeTest {X : Type} [TopologicalSpace X] (o : X) : Prop :=
  ∃ V ∈ 𝓝 o, IsSimplyConnected (V \ {o})

theorem every_deletion (K : Input) :
    ContractibleSpace ↥((Set.univ : Set K.1.space) \ {marked K}) := by
  obtain ⟨M, hom, rfl⟩ := cases_input K
  exact global_contractible M.2.2.nonempty

theorem always_some (K : Input) : SomeTest (marked K) := by
  obtain ⟨M, hom, rfl⟩ := cases_input K
  exact ⟨univ, Filter.univ_mem, global_simple M.2.2.nonempty⟩

theorem some_decidable : DecidableFrom (·.1.faces) {K : Input | SomeTest (marked K)} := by
  have eq : {K : Input | SomeTest (marked K)} = univ := Set.eq_univ_of_forall always_some
  rw [eq, decidableFrom_faces]
  unfold IsDecidable
  simp only [Set.mem_univ, decide_true]
  computable

theorem fails_at_some_pole (reduction : SphereReduction) :
    ∃ K : Input, SomeTest (marked K) ∧ ¬ShellPass K := by
  by_contra! h
  have eq : {K : Input | ShellPass K} = {K : Input | SomeTest (marked K)} :=
    Set.ext fun K => ⟨fun _ => always_some K, fun hp => h K hp⟩
  apply undecidable_shell reduction
  rw [eq]
  exact some_decidable

#print axioms every_deletion
#print axioms always_some
#print axioms some_decidable
#print axioms fails_at_some_pole
end Audit142
end
