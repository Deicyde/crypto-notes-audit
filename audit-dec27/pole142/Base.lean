import FourSphere.Consequences.Suspension

/- Test the neighbourhood quantifier of Corollary 7.4 at a single marked vertex. -/
noncomputable section
namespace Audit142
open FourSphere FourSphere.SimplicialComplex Set Topology

def LocalTest {X : Type} [TopologicalSpace X] (o : X) : Prop :=
  ∀ U ∈ 𝓝 o, ∃ V ∈ 𝓝 o, V ⊆ U ∧ IsSimplyConnected (V \ {o})

def pole (K : SimplicialComplex) (ne : K.space.Nonempty) : K.suspension.space :=
  ⟨withPoles 1 0 0, by
    obtain ⟨y, hy⟩ := ne
    exact (mem_suspension ⟨y,hy⟩).2 ⟨1,0,y,hy,by simp,by simp⟩⟩

def star (K : SimplicialComplex) : Set K.suspension.space := {x | 0 < x.1 0}

theorem star_near (K : SimplicialComplex) (ne : K.space.Nonempty) : star K ∈ 𝓝 (pole K ne) :=
  by
    have op : IsOpen {x : K.suspension.space | 0 < x.1 0} :=
      isOpen_lt continuous_const ((continuous_apply 0).comp continuous_subtype_val)
    exact op.mem_nhds (show (0 : ℝ) < 1 from zero_lt_one)

#print axioms pole
#print axioms star_near
end Audit142
end
