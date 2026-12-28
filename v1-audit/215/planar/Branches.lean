namespace CircularFlows
open CircularFlows

variable {V W E A : Type} {H : Multigraph V E} {Γ : Multigraph W A}

/-- Every branch is nonempty and connected, including those of isolated vertices. -/
def Rooted (M : H.Minor Γ) : Prop :=
  ∀ v, M.root v ∈ M.branch v ∧ ∀ w ∈ M.branch v, Γ.ReachableIn (M.branch v) (M.root v) w

/-- Remove unused components, retaining exactly the same assigned edges and roots. -/
theorem trim (M : H.Minor Γ) (roots : ∀ v, M.root v ∈ M.branch v) :
    ∃ N : H.Minor Γ, Rooted N ∧ N.edge = M.edge ∧ N.root = M.root := by
  let B (v : V) := {w | Γ.ReachableIn (M.branch v) (M.root v) w}
  have keep {v w} (h : Γ.ReachableIn (M.branch v) (M.root v) w) :
      Γ.ReachableIn (B v) (M.root v) w := h.mono fun _ r => r
  have disjoint {v u w} (hv : w ∈ B v) (hu : w ∈ B u) : v = u :=
    M.disjoint (Multigraph.ReachableIn.mem hv) (Multigraph.ReachableIn.mem hu)
  let N : H.Minor Γ := ⟨B, M.root, M.edge, disjoint, fun e => keep (M.tail_joined e),
    fun e => keep (M.head_joined e)⟩
  exact ⟨N, fun v => ⟨Multigraph.ReachableIn.refl (roots v), fun w h => keep h⟩, rfl, rfl⟩

end CircularFlows
