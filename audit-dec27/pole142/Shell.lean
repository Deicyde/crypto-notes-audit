import Base

/- Adapted from FourSphere/Consequences/Suspension.lean (CC0).
   The projection does not use a chart. Compactness puts a whole
   parallel copy of the equator inside any given neighbourhood. -/
noncomputable section
namespace Audit142
open FourSphere FourSphere.SimplicialComplex Set Topology

open unitInterval in
/-- The identity on the equator factors through any punctured neighbourhood
of the north pole in the open northern cone. No connectedness is required. -/
theorem split_shell {K : SimplicialComplex} (ne : K.space.Nonempty)
    {V : Set K.suspension.space} (near : V ∈ 𝓝 (pole K ne)) (north : V ⊆ star K) :
    ∃ (up : C(K.space, ↥(V \ {pole K ne}))) (down : C(↥(V \ {pole K ne}), K.space)),
      down.comp up = ContinuousMap.id _ ∧ ∀ z, (down z).1 = toEquator z.1.1 := by
  let level (t : I) (y : K.space) : K.suspension.space := ⟨withPoles (1 - t) 0 ((t : ℝ) • y.1),
    (mem_suspension ne).2 ⟨1 - t, 0, y, y.2, by simpa using And.symm t.2, by simp⟩⟩
  have cont : Continuous fun a : I × K.space => level a.1 a.2 := by fun_prop
  have top (y) : level 0 y = pole K ne := by
    apply Subtype.ext
    change withPoles (1 - ((0 : I) : ℝ)) 0 (((0 : I) : ℝ) • y.1) = withPoles 1 0 0
    simp
  let Shell : Set K.suspension.space := V \ {pole K ne}
  let χ (z : K.suspension.space) : ℕ → ℝ := z.1
  have hχ : ContinuousOn χ Shell := continuous_subtype_val.continuousOn
  have below {z} (hz : z ∈ Shell) : 1 - χ z 0 - χ z 1 ≠ 0 ∧ toEquator (χ z) ∈ K.space := by
    have positive : 0 < χ z 0 := north hz.1
    obtain ⟨a, b, y, hy, ⟨-, -, -, poles⟩, eq⟩ := (mem_suspension ne (x := χ z)).1 z.2
    rw [← eq] at positive ⊢
    obtain rfl : b = 0 := poles.resolve_left (ne_of_gt positive)
    have nz : 1 - a - 0 ≠ 0 := fun h => by
      obtain rfl : a = 1 := by linarith
      have same : z = pole K ne := by
        apply Subtype.ext
        change χ z = withPoles 1 0 0
        rw [← eq]
        simp
      exact hz.2 same
    exact ⟨nz, by rwa [toEquator_withPoles nz]⟩
  have weight := continuousOn_pi.1 hχ
  have down : IsMap (fun z => toEquator (χ z)) Shell K.space :=
    ⟨(((continuousOn_const.sub (weight 0)).sub (weight 1)).inv₀ fun _ h => (below h).1).smul
      (continuousOn_pi.2 fun v => weight (v + 2)), fun _ h => (below h).2⟩
  obtain ⟨t, t_pos, inside⟩ : ∃ t > 0, ∀ y ∈ univ, level t y ∈ V := by
    have := isCompact_iff_compactSpace.1 K.isCompact_space
    have : (𝓝[>] (0 : I)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
    refine Filter.Eventually.exists_gt <| isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
    have h : V ∈ 𝓝 (level 0 y) := by rw [top]; exact near
    exact cont.continuousAt.eventually_mem h
  have mem (y) : level t y ∈ Shell := by
    refine ⟨inside y trivial, fun zero => ?_⟩
    have eq : (1 : ℝ) - t = 1 := congrArg (fun x : K.suspension.space => x.1 0)
      (show level t y = pole K ne from zero)
    simp [t_pos.ne'] at eq
  let up : C(K.space, Shell) :=
    ⟨fun y => ⟨_, mem y⟩, (cont.comp (.prodMk_right t)).subtype_mk _⟩
  refine ⟨up, down.toContinuousMap, ContinuousMap.ext fun y => Subtype.ext ?_, fun _ => rfl⟩
  show toEquator (level t y) = y
  simpa [level] using toEquator_withPoles (a := 1 - t) (b := 0) (by simpa using t_pos.ne') y

/-- The shell itself supplies path connectedness via the projection. -/
theorem of_shell_nonempty {K : SimplicialComplex} (ne : K.space.Nonempty)
    {V : Set K.suspension.space} (near : V ∈ 𝓝 (pole K ne)) (north : V ⊆ star K)
    (simple : IsSimplyConnected (V \ {pole K ne})) : IsSimplyConnected K.space := by
  obtain ⟨up, down, same, -⟩ := split_shell ne near north
  have undoPoint (x) : down (up x) = x := DFunLike.congr_fun same x
  have connected : IsPathConnected K.space := by
    obtain ⟨x⟩ := ne.to_subtype
    refine .of_base x fun y => ?_
    exact ⟨((simple.isPathConnected.path (up x) (up y)).map down.continuous).cast
      (undoPoint x).symm (undoPoint y).symm⟩
  refine .of_homotopic connected fun p q => ?_
  have undo {f : C(K.space, K.space)} (eq : f = .id _) (h : (p.map f.continuous).Homotopic (q.map f.continuous)) :
      p.Homotopic q := by subst eq; exact h
  exact undo same ((simple.homotopic (p.map up.continuous) (q.map up.continuous)).map down)

theorem of_shell {K : SimplicialComplex} (connected : IsPathConnected K.space)
    {V : Set K.suspension.space} (near : V ∈ 𝓝 (pole K connected.nonempty)) (north : V ⊆ star K)
    (simple : IsSimplyConnected (V \ {pole K connected.nonempty})) : IsSimplyConnected K.space :=
  of_shell_nonempty connected.nonempty near north simple

#print axioms split_shell
#print axioms of_shell_nonempty
#print axioms of_shell
end Audit142
end
