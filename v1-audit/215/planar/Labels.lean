namespace CircularFlows
open Fin.CommRing

variable {V : Type} {G : SimpleGraph V} {k : ℕ}

/-- Integral lifts of circular labels with numerator p and denominator q. -/
def Labelled (G : SimpleGraph V) (p q : ℕ) : Prop :=
  ∃ z : V → ℤ, ∀ u v, G.Adj u v → (q : ℤ) ≤ |z u - z v| ∧ |z u - z v| ≤ (p : ℤ) - q

theorem residue_step (pos : 1 ≤ k) {a b : Fin (2*k+1)} (h : (a - b).val = 1) :
    let z := fun c : Fin (2*k+1) => (((k : Fin (2*k+1)) * c).val : ℤ)
    (k : ℤ) ≤ |z a - z b| ∧ |z a - z b| ≤ ((2*k+1 : ℕ) : ℤ) - k := by
  have eq : a = 1+b := sub_eq_iff_eq_add.mp (Fin.ext (by
    rwa [Fin.val_one', Nat.mod_eq_of_lt (by omega)]))
  dsimp only
  rw [eq, mul_add, mul_one, Fin.val_add_eq_ite]
  have hk : (k : Fin (2*k+1)).val = k := by rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
  rw [hk]
  split_ifs <;> rw [le_abs, abs_le] <;> omega

theorem labels_iff_cycle (pos : 1 ≤ k) :
    Labelled G (2*k+1) k ↔ Nonempty (G →g SimpleGraph.cycleGraph (2*k+1)) := by
  constructor
  · rintro ⟨z,h⟩
    refine ⟨⟨fun v => 2 * (z v : Fin (2*k+1)), fun {u v} adj => ?_⟩⟩
    wlog le : z v ≤ z u generalizing u v
    · exact (this adj.symm (le_of_not_ge le)).symm
    obtain ⟨lo,hi⟩ := h u v adj
    rw [abs_of_nonneg (sub_nonneg.2 le)] at lo hi
    have next {a b : Fin (2*k+1)} (eq : b = a+1) : (SimpleGraph.cycleGraph _).Adj a b :=
      SimpleGraph.cycleGraph_adj'.2 (.inr (by rw [eq, add_sub_cancel_left, Fin.val_one', Nat.mod_eq_of_lt (by omega)]))
    have zero : (2*k+1 : Fin (2*k+1)) = 0 := by exact_mod_cast Fin.natCast_self (2*k+1)
    obtain eq | eq : z u = z v + k ∨ z u = z v + k + 1 := by omega
    · exact next (by rw [eq]; push_cast; linear_combination -zero)
    · exact (next (by rw [eq]; push_cast; linear_combination zero)).symm
  · rintro ⟨c⟩
    refine ⟨fun v => ((k : Fin (2*k+1)) * c v).val, fun u v h => ?_⟩
    obtain left | right := SimpleGraph.cycleGraph_adj'.mp (c.map_rel h)
    · exact residue_step pos left
    · rw [abs_sub_comm]
      exact residue_step pos right

end CircularFlows
