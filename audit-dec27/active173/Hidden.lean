import Guard

/-! Restrict the hidden oracle to addresses that occur. Adapted from
Note 173, Arithmetic/Provable/Lift.lean, deltaTwo_hidden (CC0).
Uncolored rows are required only at addresses in the guard. -/
namespace Active173
open DepthHierarchy DepthHierarchy.Arithmetic DepthHierarchy.Arithmetic.Provable

def picked {M : Type} [Numbers M] (η : Family) (α : M → Prop) (a y : M) : Prop :=
  Used η a y ∧ Provable.hidden η α a y

theorem used_term (η : Family) {n : ℕ} (t : Term n) :
    Definable (n := n+1) 1 true fun _ _ _ v => Used η (v 0) (eval (fun k => v k.succ) t) := by
  simp only [Used, Family.Some]
  definable
  all_goals exact likeTerm_eval t _

theorem delta_picked {M : Type} [Numbers M] {η : Family} {α : M → Prop} {a : M}
    (one : ∀ y, Used η a y → OneUncolored α a (tuple [y])) :
    DeltaTwo α a (picked η α a) := by
  intro p n t
  have active : Definable (n := n+1) 2 p fun _ _ _ v =>
      Used η (v 0) (eval (fun k => v k.succ) t) := (used_term η t).up
  cases p with
  | false =>
    have every : Definable (n := n+1) 2 false fun _ _ α v =>
        let y := eval (fun k => v k.succ) t
        ∀ r < rows (v 0), Uncolored α (v 0) (tuple [y]) r → α (value y r) := by
      simp only [Uncolored, color, value, rows]
      definable
      all_goals exact likeTerm_eval t _
    obtain ⟨ψ,hψ,e⟩ := active.and every
    refine ⟨ψ,hψ,fun v => (e M α (Fin.cons a v)).trans ?_⟩
    constructor
    · rintro ⟨used,all⟩
      obtain ⟨r,hr,h⟩ := (one _ used).some
      exact ⟨used, small used, r, hr, h, all r hr h⟩
    · rintro ⟨used,H⟩
      exact ⟨used,fun r hr h => (hidden_iff (η := η) (small used) (one _ used) hr h).mp H⟩
  | true =>
    have someRow : Definable (n := n+1) 2 true fun _ _ α v =>
        Provable.hidden η α (v 0) (eval (fun k => v k.succ) t) := by
      simp only [Provable.hidden, Uncolored, color, value, rows]
      definable
      all_goals exact likeTerm_eval t _
    obtain ⟨ψ,hψ,e⟩ := active.and someRow
    exact ⟨ψ,hψ,fun v => e M α (Fin.cons a v)⟩

#print axioms used_term
#print axioms delta_picked
end Active173
