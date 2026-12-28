
/-!
The exact parameter range of the proof using triangle layouts.
The necessity here concerns the layout and the stated obstruction budget together.
-/
namespace CircularFlows.Counterexample
open CircularFlows Finset

theorem audit_layout_iff (k i : ℕ) :
    3 + 2 * i ≤ k ↔
    ∃ (q : ℕ) (corner : Fin q → Fin 3 → Fin (4 * k)) (port : Fin (2 * k + i) → Fin (4 * k)),
      IsLayout corner port ∧ q + i < k ∧
      (wheel (4 * k + 1) (gadget corner port)).IsLoopless ∧
      (wheel (4 * k + 1) (gadget corner port)).IsEdgeConnected (min (4 * k + 1) (2 * (2 * k + i))) ∧
      ¬(wheel (4 * k + 1) (gadget corner port)).HasModuloOrientation (2 * k + 1) := by
  constructor
  · intro hk
    obtain ⟨corner, port, layout⟩ :=
      exists_layout (n := 4 * k) (q := k - 1 - i) (d := 2 * k + i) (by omega) (by omega) (by omega)
    exact ⟨k - 1 - i, corner, port, layout, by omega, wheel_isLoopless (by omega) layout.isLoopless,
      wheel_isEdgeConnected (d := 2 * k + i) (l := min (4 * k + 1) (2 * (2 * k + i))) (by omega) (by omega) (le_card_cut_of_separates corner port)
        (layout.le_card_cut (by omega) (by omega)),
      wheel_not_hasModuloOrientation (m := 2 * k + 1) ⟨2 * k, by omega⟩ (by omega) (gadget_cannotCarry (i := i) (k := k) corner port (by omega) le_rfl)⟩
  · rintro ⟨q, corner, port, layout, short, _⟩
    let name : (Fin q × Fin 3) ⊕ Fin (2 * k + i) → Fin (4 * k) :=
      Sum.elim (fun p => corner p.1 p.2) port
    have onto : Function.Surjective name := by
      intro v
      obtain ⟨a, j, h⟩ | ⟨j, h⟩ := layout.covers v
      · exact ⟨.inl (a, j), h⟩
      · exact ⟨.inr j, h⟩
    have le := Fintype.card_le_of_surjective name onto
    rw [Fintype.card_sum, Fintype.card_prod] at le
    simp only [Fintype.card_fin] at le
    omega

end CircularFlows.Counterexample

#print axioms CircularFlows.Counterexample.audit_layout_iff
